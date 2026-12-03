package frflow.proof.obligation

import cats.data.NonEmptyList
import frflow.core.analysis.resolution.{Callees, Constrained, Resolved, SaysWhat}
import frflow.core.name.{NodeId, SymbolName}
import frflow.core.spec.NodeKind
import frflow.core.ty.Ty
import frflow.core.vocab.SymbolType
import frflow.proof.terms.{Among, Computes}

/** What must hold of a node, each read off its statement, its place and the code (owner §15), in today's order:
  * `complete` (proven from its parts), `feasible`, `impl` (checked against the proven code of the Definitions it
  * mentions), `made_<maker>` (an `always[T]` met by what each maker gives). What holds of the theory
  * as a whole (consistency, vacuity, the examples) is `Joint`'s.
  */
object Required:
  /** Each proven by FrFlow's automation, or by the theorem of its name in the node's proof file (`authored`). */
  def of(r: Resolved, authored: Set[(NodeId, ObligationName)], n: NodeId): List[Obligation] =
    (complete(r, n).map(Obligation(ObligationName.Complete, _, Discharge.Auto, completes(r, n))).toList ++
      feasible(r, authored, n) ++ impl(r, n) ++ Made.of(r, n) ++
      Made.atCalls(r, n) ++ Made.outside(r, n))
      .map(o => if authored((n, o.name)) then o.copy(discharge = Discharge.Authored) else o)

  /** `∀ U, C1 → … → Cn → M → N`, of a node not checked against proven code: its parts, and what the makers its parts'
    * claims are about make (`Made.taken`). A claim about an execution of code read is asked it with no part too,
    * `∀ U, N`: it is proven of every execution of the code, or stands unproven.
    */
  def complete(r: Resolved, n: NodeId): Option[Prop] =
    val parts = r.theory.refinement.parts(n)
    val taken = Hyp.parts(parts) ++ Made.taken(r, n).map(_._3)
    Option.when(SaysWhat.checkedAgainst(r.theory, n).isEmpty && (parts.nonEmpty || ofCodeAlone(r, n)))(
      Prop.over(List(n), if taken.isEmpty then Prop.claim(n) else Prop.Implies(taken, Prop.claim(n))))

  /** A claim with no part about an execution of code read. */
  def ofCodeAlone(r: Resolved, n: NodeId): Boolean =
    r.theory.refinement.parts(n).isEmpty && SaysWhat.ofExecution(r.theory, n) &&
      r.theory.node(n).exists(_.statement.kind == NodeKind.Claim)

  private def completes(r: Resolved, n: NodeId): String = r.theory.refinement.parts(n) match
    case Nil   => s"${n.value} holds of every execution of the code read."
    case parts => s"The parts of ${n.value} (${parts.map(_.value).mkString(", ")}) together make it."

  /** `∃ U, C1 ∧ … ∧ Cn`, asked of an authored `complete` on a node nothing witnesses. */
  private def feasible(r: Resolved, authored: Set[(NodeId, ObligationName)], n: NodeId): List[Obligation] =
    val asked = authored((n, ObligationName.Complete)) && (!Witnessed.below(r, n) ||
      authored((n, ObligationName.Feasible)))
    val how = if authored((n, ObligationName.Feasible)) then Discharge.Authored else Discharge.Auto
    NonEmptyList.fromList(r.theory.refinement.parts(n)).filter(_ => asked && complete(r, n).nonEmpty).toList.map(ps =>
      Obligation(ObligationName.Feasible, Prop.Exists(n :: ps.toList, Prop.Both(ps.map(Prop.claim))), how,
        s"Some world meets the parts of ${n.value}: its authored proof does not rest on a contradiction."))

  /** `∀ U, H → claim[ds := code]`: the statement asked of the proven code of every Definition it mentions at once
    * (each define): "Every result of D meets N, given what … promise"
    * (today's words). `H` is every part the node states (a design states nothing), the same code put in each where
    * it mentions the Definition: a part about a Definition the code calls, or about the node's own Definitions and
    * Declarations (sound: each part is checked against the same code, and `Validate` refuses a circle). A leaf's is
    * what its code relies on, as written: the statements about what the code calls (`Resolved.reliesOn`). A fixed
    * value the claim or its code reads stands as that value (2.7), in the claim and in each part reading it. The
    * members of a structure the claim reaches through its holder (`CodeTable.held`) are left as they are stated:
    * known by the parts, as what the holder's code calls is. A member a method of the code read computes
    * (`Computes`) is left as it is stated too, and taken to be what the method computes: the statement is of the
    * code read, not of the member's define. Where the holder's own member is such a one, so is each member the
    * claim mentions of a structure reached through it: the holder's code read calls that method. So is each
    * such member a part mentions: the part is then a statement about what the same method computes. What holds
    * of a member's calls among others stands as what the code read says it is (`Among`), in the claim and in
    * each part.
    */
  def impl(r: Resolved, n: NodeId): List[Obligation] =
    SaysWhat.checkedAgainst(r.theory, n).toList.map { all =>
      val hyps = hypotheses(r, n)
      val among = Among.among(r.theory, (n :: hyps).flatMap(Constrained.of(r.theory, _)).distinct)
      val (c, computed) = ofCode(r, n, all, among.nonEmpty)
      val fixed = Fixed.of(r, (n :: hyps).flatMap(Constrained.of(r.theory, _)) ++ c.standsFor.keys) ++
        among.map(_ -> Substitute.Among)
      val code = (c.standsFor -- computed).collect { case (s, Some(d)) => s -> Substitute.Code(d) } ++ fixed
      val parts = r.theory.refinement.parts(n).toSet
      val assumed = hyps.map(h => if !parts(h) then Hyp.of(h)
        else Hyp(Hyp.of(h).name, Prop.ClaimOf(h, code.filter((s, _) => fixed.contains(s) || mentions(r, h, s)))))
      val goal = Prop.over(Nil, Prop.Implies(assumed, Prop.ClaimOf(n, code)))
      Obligation(ObligationName.Impl, if computed.isEmpty && among.isEmpty then goal else Prop.OfCode(computed, goal),
        Discharge.Auto, met(n, c, computed) + givenWhat(hyps))
    }

  /** The code a node is asked of, and the members a method of the code read computes: those among that code,
    * and those the statements it is proven from mention, which are then statements about the same code. A node
    * that says what holds of a member's calls among others (`runs`) is of the code read as one whose own member
    * is computed is.
    */
  private def ofCode(r: Resolved, n: NodeId, all: Callees, runs: Boolean): (Callees, List[SymbolName]) =
    def computed(ss: Iterable[SymbolName]) = ss.toList.filter(Computes.of(r.theory, _).nonEmpty)
    val own = reached(r, n, all)
    val among = computed(all.standsFor.keys)
    if computed(own.standsFor.keys).isEmpty && !runs then (own, Nil)
    else (own.copy(standsFor = own.standsFor ++ all.standsFor.view.filterKeys(among.contains)),
      (among ++ computed(hypotheses(r, n).flatMap(Constrained.of(r.theory, _)))).distinct.sortBy(_.value))

  /** Whose results meet the node, in words: each define's, and of a member the code read computes, that code's. */
  private def met(n: NodeId, c: Callees, computed: List[SymbolName]): String =
    c.standsFor.toList.map((s, d) =>
      d.filterNot(_ => computed.contains(s)).fold(s"the code read for ${s.value}")(_.value)) match
      case Nil => s"${n.value} holds"
      case of  => s"Every result of ${of.mkString(" and ")} meets ${n.value}"

  /** The code a node is asked of, less that of the structures it reaches through their holder. */
  private def reached(r: Resolved, n: NodeId, c: Callees): Callees =
    val through = Constrained.of(r.theory, n).flatMap(r.theory.code.held.getOrElse(_, Set.empty)).toSet
    c.copy(standsFor = c.standsFor.filterNot((s, _) => through(s)))

  /** What `impl` of a node rests on: the parts it states, or for a leaf what its code relies on. The circles
    * `Validate` refuses are walked along the same (`Resolve.circles`), a claim about other code that would close
    * one left out (`Relying`).
    */
  def hypotheses(r: Resolved, n: NodeId): List[NodeId] = r.provenFrom(n)

  private def mentions(r: Resolved, n: NodeId, s: SymbolName): Boolean = Constrained.of(r.theory, n).contains(s)

  private[obligation] def givenWhat(hyps: List[NodeId]): String =
    if hyps.isEmpty then "." else s", given what ${hyps.map(_.value).mkString(", ")} promise."

  private[obligation] def typeOf(r: Resolved, op: SymbolName): Option[Ty] =
    r.theory.vocabulary.symbol(op).map(_.ty).collect { case SymbolType.Typed(t) => t }
