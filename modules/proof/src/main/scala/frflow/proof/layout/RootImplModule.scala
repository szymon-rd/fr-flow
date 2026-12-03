package frflow.proof.layout

import cats.data.NonEmptyList
import frflow.core.analysis.resolution.{Callees, Resolved}
import frflow.core.name.{ProverNames, NodeId, SymbolName}
import frflow.core.spec.Range
import frflow.proof.prover.ast.*
import frflow.proof.obligation.{Fixed, Hyp, Prop, Substitute}
import frflow.proof.terms.{Among, Computes, TermTable}

/** `RootImpl.v`: `root_impl`, each root resting on proven code holds of that code (every Definition with proven
  * code standing as it, `σ`; a member a method of the code read computes standing as it is stated, taken to be
  * what the method computes where a proof applied is of that code), from what it trusts only: the leaves below it
  * no proven code stands for. Composed from every node's `holds` and every proven implementation's `impl`
  * (`Composition`); several roots are proven together.
  */
object RootImplModule:
  def of(r: Resolved, table: TermTable): Option[ProverModule] = of(Lowering(r, table))

  /** The roots `root_impl` states: each stated over every possible value, resting, through its parts, on proven
    * code.
    */
  def roots(l: Lowering): List[NodeId] =
    val c = Composition(l)
    def reaches(n: NodeId): Boolean = c.coded(n) || (c.composed(n) && c.leaves(n).exists(reaches))
    l.resolved.theory.refinement.roots.filter(n => n.statement.stated && n.statement.range.contains(Range.Possible))
      .map(_.id).filter(reaches)

  def of(l: Lowering): Option[ProverModule] =
    val c = Composition(l)
    val σ = code(l)
    NonEmptyList.fromList(roots(l)).map { rs =>
      val statements = rs.map(n => n -> statement(l, c, σ, n))
      val proofs = statements.map((n, s) => Params.lambda(Params.of(l.props.statement(s),
        c.trusted(n).map(x => ProverNames.hypothesis(x))), c.proven(n, σ)))
      val stated = if rs.size == 1 then statements.head._2 else Prop.Both(statements.map(_._2))
      val proof = if rs.size == 1 then proofs.head else LExpr.Anonymous(proofs.toList)
      val name = Names.builtin("root_impl")
      val decls = List(Decl.Documented(s"${rs.toList.map(_.value).mkString(", ")} hold of the code, from what is " +
        "trusted.", Decl.Theorem(Nil, name, Nil, l.props.statement(stated), Proof.Below(proof), Break.SameLine)),
        Decl.PrintAxioms(Names.path(l.kb.value, "RootImpl", "root_impl")))
      val m = Imports.onto(l, ProverModule(l.layout.rootImpl, Nil, Preamble.generated,
        Names.path(l.kb.value, "RootImpl"), Nil, decls))
      m.copy(imports = (m.imports ++ l.ofCode(statements.toList.map(_._2))).distinct)
    }

  /** `∀ U, h_T₁ → … → root[σ]`: over every open term the composition names. */
  private def statement(l: Lowering, c: Composition, σ: Map[SymbolName, Substitute], n: NodeId): Prop =
    val extra = c.involved(n).flatMap(p => l.props.opens(p).symbols).distinct.filterNot(σ.contains)
    val trusted = c.trusted(n).map(x => Hyp(ProverNames.hypothesis(x), Prop.ClaimOf(x, σ)))
    val stated = Prop.Forall(Nil, Prop.ForEvery(extra, Prop.Implies(trusted, Prop.ClaimOf(n, σ))))
    val taken = c.involved(n).flatMap {
      case Prop.OfCode(members, _) => members
      case _                       => Nil
    }.distinct
    if taken.isEmpty then stated else Prop.OfCode(taken, stated)

  /** The members a method of the code read computes: each stands as it is stated, not as its define. A proof the
    * composition applies that is of the code read takes it to be what the method computes, and so does the root.
    */
  private def computed(l: Lowering): List[SymbolName] = Computes.all(l.resolved.theory).map(_.member)

  /** Each Definition with proven code, standing as that code, but a member the code read computes; each with a
    * fixed value, as that value (as `impl` states it, `Fixed`); what holds of a member's calls among others, as
    * what the code's runs say.
    */
  private def code(l: Lowering): Map[SymbolName, Substitute] =
    val t = l.resolved.theory
    t.code.attached.keys.toList.filterNot(computed(l).contains).flatMap(s =>
      Callees.ofDefinition(t, s).flatMap(_.standsFor.get(s).flatten).map(s -> Substitute.Code(_))).toMap ++
      Fixed.of(l.resolved, t.code.attached.keys) ++
      Among.among(t, t.code.attached.keys.toList).map(_ -> Substitute.Among)
