package frflow.proof.whole

import frflow.core.analysis.resolution.{Callees, Resolved}
import frflow.core.name.SymbolName
import frflow.proof.obligation.{Discharge, Prop}
import frflow.proof.terms.Computes

/** A statement of the theory as a whole about members a method of the code read computes (`Computes`). It binds
  * each such member as a function and takes it to be what the method computes (`Prop.OfCode`), as a claim's
  * `impl` does: no term compiled from the member's body stands in it. Rocq decides it through the members' model
  * lemmas (`Lemmas_Model_<member>` of `Proofs/<Model>/Lemmas.v`, each saying which function the code computes):
  * with one for every member, each member is replaced by its function; with one missing, nothing is replaced
  * and only the claims are left to decide it.
  */
object Modelled:
  /** The members among `symbols`, and those their code reaches: a member before the members its code calls,
    * whose functions its own lemma is given.
    */
  def of(r: Resolved, symbols: List[SymbolName]): List[SymbolName] =
    Callees.reaching(r.theory, symbols.distinct).filter(Computes.of(r.theory, _).nonEmpty).distinct
      .sortBy(m => (-Callees.reaching(r.theory, List(m)).size, m.value))

  /** `body` for every meaning of `symbols` and every function the code computes for each of `members`. */
  def over(members: List[SymbolName], symbols: List[SymbolName], body: Prop): Prop =
    if members.nonEmpty then Prop.OfCode(members, Prop.ForEvery((symbols ++ members).distinct, body))
    else if symbols.nonEmpty then Prop.ForEvery(symbols, body)
    else body

  /** How a statement over `members` is met: as `next`, through their model lemmas when each has one; a statement
    * nothing meets yet stays so.
    */
  def by(members: List[SymbolName], lemmas: Set[SymbolName], next: Discharge): Discharge =
    if members.isEmpty || !members.forall(lemmas) || next == Discharge.Unwitnessed then next
    else Discharge.Modelled(members, next)

  /** The members no model lemma is given for. */
  def missing(members: List[SymbolName], lemmas: Set[SymbolName]): List[SymbolName] = members.filterNot(lemmas)
