package frflow.project.pipeline

import frflow.core.analysis.outside.Reads
import frflow.core.analysis.resolution.Constrained
import frflow.core.analysis.Checking
import frflow.core.graph.Walk
import frflow.core.name.NodeId
import frflow.core.spec.{Node, NodeKind}
import frflow.decision.review.{ProofStanding, Unproven}
import frflow.proof.audit.Obligations
import frflow.proof.obligation.{Made, ObligationName}
import frflow.proof.obligation.ObligationName.{Complete, Consistent, Impl, Inhabited, RootImpl, Tried}
import frflow.proof.obligation.TryKind.{Clash, Idle, Needed}
import frflow.proof.verdict.{CheckStatus, ObligationStatus, Result}
import frflow.proof.verdict.ObligationStatus.{NotShown, Proven, Shown}

/** What of a node is not proven again, whether its parts make it and whether Rocq proves its code, read off its
  * current check and the theory's consistency: today's `Proofs.unproven` and `Mechanical.partsMake`, line for line,
  * less the examples (nothing depends on them) and with consistency (owner §18). A check whose key moved is not
  * current, so it proves nothing.
  */
object ReadProof:
  def of(a: Analysis, n: Node): ProofStanding =
    val rs = a.current(n.id).toList.flatMap(_.results)
    ProofStanding(unproven(a, n, rs), partsMake(a, n.id, rs), codeProven(rs))

  private def unproven(a: Analysis, n: Node, rs: List[Result]): List[Unproven] =
    val (before, after) = local(a, n, rs)
    (before ++ kept(a, n.id, rs) ++ after).distinct

  /** Its own standing, all but what rests on the rules it takes: its check, its obligations and tries, nothing below
    * it; and the makers below its step, its consistency.
    */
  private def local(a: Analysis, n: Node, rs: List[Result]): (List[Unproven], List[Unproven]) =
    (List(check(a, n), open(a, n, rs), nothingBelow(a, n)).flatten,
      List(made(a, n.id), consistent(a, n.id)).flatten)

  private def check(a: Analysis, n: Node): List[Unproven] =
    val proven = a.current(n.id).exists(_.status == CheckStatus.Proven)
    Option.when(n.statement.stated && !proven)(Unproven.Check).toList

  /** Each obligation it was asked that is not proven, each try that shows something wrong. A claim with no part
    * asked `complete` is one about an execution of code: not proven of the code.
    */
  private def open(a: Analysis, n: Node, rs: List[Result]): List[Unproven] = rs.collect {
    case Result(Complete, s, _) if s != Proven      =>
      if a.decided.theory.refinement.parts(n.id).isEmpty then Unproven.OfCode else Unproven.Parts
    case Result(Tried(Needed(p)), Shown, _)         => Unproven.NotNeeded(p)
    case Result(Tried(Clash), Shown, _)             => Unproven.Clash
    case Result(Impl, s, _) if s != Proven          => Unproven.Implementation
    case Result(RootImpl, s, _) if s != Proven      => Unproven.RootImpl
    case Result(Tried(Idle), Shown, _)              => Unproven.Idle
  }

  /** A claim nothing checks: no parts, and no code proven against it, nor where its values are made or kept (a
    * hypothesis callers' proofs take checks nothing).
    */
  private def nothingBelow(a: Analysis, n: Node): List[Unproven] =
    val t = a.decided.theory
    val checked = Checking.of(t, n.id).exists {
      case Checking.FromParts(_) | Checking.AgainstCode(_, _) | Checking.WhereMade(_, _) |
          Checking.SaysWhatIs(_, _) => true
      case _ => false
    }
    val leaf = n.statement.kind == NodeKind.Claim && t.refinement.parts(n.id).isEmpty && !checked
    Option.when(leaf)(Unproven.NothingBelow).toList

  /** Each rule it rests on whose own standing is not proven, for any reason (`local`: its check, its obligations,
    * its consistency), or which no value meets (`vacant`): of a statement taking
    * a rule as a hypothesis (`Reads.taken`), each such rule, and of an `always`, itself; and through each obligation
    * of a rule, the rules it takes in turn (`Obligations.takes`, one case per kind), all the way down. A rule open
    * only through another is named by that other: `Kept` names where the standing fails. The rules are kept together,
    * a joint induction, so a cycle of rules each proven of its own is settled proven, and one open makes every rule
    * reaching it open.
    */
  private def kept(a: Analysis, id: NodeId, rs: List[Result]): List[Unproven] =
    val t = a.decided.theory
    def results(rule: NodeId) = if rule == id then rs else a.current(rule).toList.flatMap(_.results)
    def takes(x: NodeId) = results(x).map(_.name).distinct.flatMap(Obligations.takes(a.decided, x, _))
    def below(rule: NodeId) = takes(rule).filter(r => t.node(r).exists(_.statement.rule))
    def own(rule: NodeId) = t.node(rule).exists(n => local(a, n, results(rule)) != (Nil, Nil)) || vacant(a, rule)
    val start = (if t.node(id).exists(_.statement.rule) then List(id) else Nil) ++ Reads.taken(t, id) ++ below(id)
    Walk.breadthFirst(start.distinct, identity)(below).filter(own).map(Unproven.Kept(_)).distinct

  /** What leaves a rule open beyond its own obligations: a value no rule allows (its `inhabited_` not proven: what
    * rests on a rule nothing meets is proven of nothing).
    */
  private def vacant(a: Analysis, rule: NodeId): Boolean =
    val proven = a.wholeCheck.toList.flatMap(_.results).collect { case Result(n, Proven, _) => n }.toSet
    a.whole.exists(_.name == Inhabited(rule)) && !proven(Inhabited(rule))

  /** Of a step taking what the makers below it make (`Made.taken`), each rule whose `made_<maker>` is not proven, or
    * the `made_` of a maker it calls, which that `made_` takes (`Made.resting`): the step rests on each (step 12
    * ruling), so a maker breaking the rule through its callee leaves the step unproven too.
    */
  private def made(a: Analysis, id: NodeId): List[Unproven] =
    Made.taken(a.decided, id).collect { case (rule, op, _) if Made.resting(a.decided, rule, op).exists(m =>
      !a.current(rule).exists(_.results.exists(r => r.name == ObligationName.Made(m.value) && r.status == Proven))) =>
      Unproven.Kept(rule) }.distinct

  /** At the bottom, the group it shares open values with not proven to hold together; proven from parts, a
    * statement below it
    * about a Declaration in a group not proven (owner §28: its step takes what the Declarations are as hypotheses,
    * and only their group shows they can hold together). Each is its consistency not proven, and the proof is red.
    * Vacuity is warned of, not gated on.
    */
  private def consistent(a: Analysis, id: NodeId): List[Unproven] =
    val t = a.decided.theory
    val proven = a.wholeCheck.toList.flatMap(_.results).collect { case Result(n, Proven, _) => n }.toSet
    val open = a.groups.filterNot((i, _) => proven(Consistent(i))).flatMap(_._2).toSet
    val below = Walk.breadthFirst(t.refinement.parts(id), identity)(t.refinement.parts).filter(n =>
      open(n) && Constrained.of(t, n).exists(Constrained.isDeclaration(t, _)))
    Option.when(open(id) || below.nonEmpty)(Unproven.Consistency).toList

  /** `complete` proven, every `needed_C` not shown, no clash shown; and it has parts. */
  private def partsMake(a: Analysis, id: NodeId, rs: List[Result]): Boolean =
    a.decided.theory.refinement.parts(id).nonEmpty && status(rs, Complete).contains(Proven) &&
      !status(rs, Tried(Clash)).contains(Shown) &&
      rs.forall { case Result(Tried(Needed(_)), s, _) => s == NotShown; case _ => true }

  /** Rocq proves its code: an `impl` or `root_impl` asked of it, and proven. */
  private def codeProven(rs: List[Result]): Boolean = rs.exists {
    case Result(Impl | RootImpl, Proven, _) => true
    case _                                  => false
  }

  private def status(rs: List[Result], name: ObligationName): Option[ObligationStatus] =
    rs.find(_.name == name).map(_.status)
