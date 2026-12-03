package frflow.proof.obligation

import frflow.core.name.SymbolName

/** How an obligation is to be met: by FrFlow's automation, by the developer's proof file, tried within a budget of
  * heartbeats (one-sided), by the witnesses FrFlow derived (`⟨w₁, …, by frflow_witness⟩`), or by nothing yet: a
  * statement no witness was found for, which shows "not proven" until the developer proves it. A statement of
  * members a method of the code read computes is met through their model lemmas (`Modelled`): each member first
  * replaced by the function its lemma says the code computes, then as `next` says. A try of such members, one of
  * which has no model lemma, is not made (`Untried`): nothing FrFlow has decides it, and it shows "not shown".
  */
enum Discharge:
  case Auto, Authored
  case Attempt(heartbeats: Int)
  case Witnessed(by: List[Supplied])
  case Unwitnessed
  case Untried
  case Modelled(members: List[SymbolName], next: Discharge)

  /** How it is met once the members' functions stand for them. */
  def last: Discharge = this match
    case Modelled(_, next) => next.last
    case other             => other

  /** The members replaced through their model lemmas, in the order replaced. */
  def modelled: List[SymbolName] = this match
    case Modelled(members, next) => members ++ next.modelled
    case _                       => Nil
