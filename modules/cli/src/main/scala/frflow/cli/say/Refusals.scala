package frflow.cli.say

import frflow.decision.review.ReviewState
import frflow.decision.rules.Refusal

/** Why a decision is refused, in words. */
object Refusals:
  def text(r: Refusal): String = r match
    case Refusal.Within(id, inner)    => s"$id: ${text(inner)}"
    case other                        => (asked orElse standing)(other)

  private val asked: PartialFunction[Refusal, String] =
    case Refusal.NoOneDecides         =>
      "who decides? pass --as NAME (or set FRFLOW_AS): your key is listed under no name in the committed deciders' list"
    case Refusal.NoReason             => "give a reason of at least three words: it is kept as part of the theory"
    case Refusal.NoNodes              => "name the nodes to accept"
    case Refusal.NothingToConfirm     => "nothing is mechanical: there is nothing to confirm"
    case Refusal.UnknownNode(id)      => s"unknown node $id"
    case Refusal.NotADecider(name)    =>
      s"your key is not listed under $name in the committed deciders' list: $name cannot decide here"

  private val standing: PartialFunction[Refusal, String] =
    case Refusal.MovedSinceSeen(id)   => s"$id changed since you saw it: look at it again"
    case Refusal.NotAProposal(id, s)  => s"$id is not a proposal: it is ${state(s)}"
    case Refusal.NotDecided(id)       => s"$id is not decided yet: there is nothing to revisit"
    case Refusal.AlreadyAccepted(id)  => s"$id is accepted already"
    case Refusal.AlreadyRevisited(id) => s"$id is to be revisited already"
    case Refusal.AcceptFirst(id)      => s"decide $id first: what rests on it is decided after it"
    case Refusal.Rewritten(ids)       => s"the ledger no longer holds what was committed of ${ids.mkString(", ")}: " +
        "restore .frflow/ledger.json from the last commit, or have a listed decider accept it as it is (rebase)"
    case Refusal.NotBelow(id, named)  => s"not decisions below $id: ${named.mkString(", ")}"
    case Refusal.NothingToRebase => "the ledger counts whole against its committed history: there is nothing to rebase"
    case Refusal.StillInModel(id)     => s"$id is still in the model: only a node gone from it is agreed gone"

  def state(s: ReviewState): String = s match
    case ReviewState.Proposed => "proposed"
    case ReviewState.Accepted => "accepted"
    case ReviewState.Review   => "to review"
    case ReviewState.Rejected => "rejected"
