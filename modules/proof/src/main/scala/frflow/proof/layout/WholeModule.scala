package frflow.proof.layout

import frflow.core.analysis.resolution.Resolved
import frflow.core.name.KbName
import frflow.proof.prover.ast.*
import frflow.proof.prover.lower.{LowerObligation, LowerProp, LowerWitness}
import frflow.proof.obligation.{Discharge, Obligation}
import frflow.proof.terms.TermTable

/** What is asked of the theory as a whole (`Joint`, `ExampleGoals`): `Whole/Spec.v`, each statement in `namespace
  * Obl`; and `Whole.v`, the theorem of each one FrFlow's witnesses meet (`frflow_witness`) or its automation
  * proves (`frflow_auto`), each with its axioms audited. A statement nothing witnesses is stated only: it shows
  * "consistency not proven" (or "not shown") until the developer's proof file (`Proofs/<Model>/Whole.v`, which
  * imports the statements alone, so a witness Rocq refuses there stops none of its proofs) proves it; an example is a
  * try, in a checks module of its own beside it. A statement met through model lemmas (`Discharge.Modelled`) has each
  * member replaced by its function first; its module imports the developer's shared lemmas.
  */
final class WholeModule(props: LowerProp[LExpr], witness: LowerWitness):
  def statements(kb: KbName, obligations: List[Obligation]): ProverModule =
    ProverModule(Layout(kb).wholeSpec, Nil, Preamble.generated, Names.path(kb.value, "Whole"), Nil,
      obligations.map(LowerObligation(props)(_)))

  def of(kb: KbName, obligations: List[Obligation]): ProverModule =
    ProverModule(Layout(kb).whole, Nil, Preamble.generated, Names.path(kb.value, "Whole"), Nil,
      obligations.map(o => o -> o.discharge.last).collect {
        case (o, Discharge.Witnessed(by)) => List(witness(o, by), audit(kb, o))
        case (o, Discharge.Auto)          =>
          val name = LowerObligation.name(o.name)
          List(Decl.Theorem(Nil, name, Nil, LExpr.Const(List(Names.builtin("Obl"), name)),
            Proof.Tactics(List("frflow_auto")), Break.SameLine), audit(kb, o))
      }.flatten)

  /** `#print axioms` of a theorem met here: what its proof rests on, audited as a node's proofs are. */
  private def audit(kb: KbName, o: Obligation): Decl =
    Decl.PrintAxioms(Names.path(kb.value, "Whole", LowerObligation.name(o.name).text))

object WholeModule:
  /** Over the FrModel's lowering environment, importing what its statements name: the statements, and FrFlow's own
    * theorems of them.
    */
  def of(r: Resolved, table: TermTable, obligations: List[Obligation]): List[ProverModule] =
    of(Lowering(r, table), obligations)

  def of(l: Lowering, obligations: List[Obligation]): List[ProverModule] =
    val made = WholeModule(l.props, LowerWitness(l.env, l.naming, l.props))
    val spec = Imports.onto(l, made.statements(l.kb, obligations))
    val whole = Imports.onto(l, made.of(l.kb, obligations))
    List(spec.copy(imports = (spec.imports ++ l.ofCode(obligations.map(_.goal))).distinct),
      whole.copy(imports = (l.layout.wholeSpec :: whole.imports ++ lemmas(l, obligations)).distinct))

  /** The developer's shared lemmas, where a statement is met through a model lemma. */
  private def lemmas(l: Lowering, obligations: List[Obligation]): List[ModuleName] =
    if obligations.exists(_.discharge.modelled.nonEmpty) then List(l.layout.lemmas) else Nil

  /** `Whole/Audit.v`: what each of the developer's proofs of the theory's obligations rests on (`Print Assumptions`,
    * which a proof file may not hold).
    */
  def audit(l: Lowering, obligations: List[Obligation]): Option[ProverModule] =
    val authored = obligations.collect { case o @ Obligation(_, _, Discharge.Authored, _) =>
      Decl.PrintAxioms(Names.path(l.kb.value, "Whole", "Proofs", LowerObligation.name(o.name).text))
    }
    Option.when(authored.nonEmpty)(ProverModule(l.layout.wholeAudit, List(l.layout.wholeProofs), Preamble.generated,
      Names.path(l.kb.value, "Whole", "Audit"), Nil, authored))

  /** `Whole/Checks/<lemma>.v`: each example tried against the claims within its budget, by FrFlow's automation
    * (the code run on the values the example gives, then the claims), over the statements alone. One module an
    * example, so that Rocq tries them side by side: in one file they ran one after another, which was most of
    * the time a model with examples took to check.
    */
  def checks(l: Lowering, obligations: List[Obligation]): List[ProverModule] =
    obligations.map(o => o -> o.discharge.last).collect { case (o, Discharge.Attempt(h)) =>
      val name = LowerObligation.name(o.name)
      val tried = Decl.Budgeted(h, Decl.Theorem(Nil, name, Nil, LExpr.Const(List(Names.builtin("Obl"), name)),
        LowerObligation.modelled(o, Proof.Tactics(List("frflow_example"))), Break.SameLine))
      ProverModule(l.layout.wholeCheck(name.text), l.layout.wholeSpec :: lemmas(l, List(o)), Preamble.generated,
        Names.path(l.kb.value, "Whole", "Checks"), Nil, List(tried))
    }
