package frflow.core.analysis.resolution

import cats.syntax.all.*
import frflow.core.code.Code
import frflow.core.expr.{Exprs, Mentions}
import frflow.core.graph.Walk
import frflow.core.name.{DefName, NodeId, SymbolName}
import frflow.core.Theory

/** The proven code of the Definitions a statement mentions: what stands for each when the statement is asked of the
  * code (the define itself; none of a member of the code read, which is taken to be what its method computes; a
  * statement relating two Definitions asks both at once), and what that code calls: a define, through the defines
  * it calls; a member of the code read, the members of the structures its class holds that its code calls.
  */
final case class Callees(standsFor: Map[SymbolName, Option[DefName]], calls: Mentions)

object Callees:
  def of(t: Theory, id: NodeId): Option[Callees] =
    Constrained.of(t, id).flatMap(op => ofDefinition(t, op).toList).reduceOption((a, b) =>
      Callees(a.standsFor ++ b.standsFor, a.calls |+| b.calls))

  /** One Definition's proven code. Of what holds of a member's calls among others, no code stands for it: it
    * reaches the member.
    */
  def ofDefinition(t: Theory, op: SymbolName): Option[Callees] = t.code.attached.get(op).map(_.code).flatMap {
    case Code.Among(member, _)  => Some(Callees(Map.empty, Mentions(List(member), Nil, Nil)))
    case Code.Computed(_, _, calls, _) => Some(Callees(Map(op -> None), Mentions(calls, Nil, Nil)))
    case code                   => code.proven.map(d => Callees(Map(op -> Some(d)), calls(t, d)))
  }

  /** A Definition's proven code and the proven code of everything it reaches (`reaching`), each standing for its
    * Definition: what a `cover_` puts in, as `impl` does.
    */
  def within(t: Theory, op: SymbolName): Callees =
    reaching(t, List(op)).flatMap(ofDefinition(t, _).toList).foldLeft(Callees(Map.empty, Mentions.empty))((a, b) =>
      Callees(a.standsFor ++ b.standsFor, a.calls |+| b.calls))

  /** `ss` and every Definition the proven code standing for them reaches, through the code standing for each
    * Definition it calls in turn: what a statement asked of the code is about, all the way down.
    */
  def reaching(t: Theory, ss: List[SymbolName]): List[SymbolName] =
    Walk.breadthFirst(ss, identity)(s => ofDefinition(t, s).toList.flatMap(_.calls.symbols))

  /** The Definitions a define calls, through the defines it calls. */
  def calledBy(t: Theory, d: DefName): List[SymbolName] = calls(t, d).symbols

  private def calls(t: Theory, d: DefName): Mentions =
    t.vocabulary.closure(List(d)).foldMap(x => Exprs.mentions(x.lambda.body))
