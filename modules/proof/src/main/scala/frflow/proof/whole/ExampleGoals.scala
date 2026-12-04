package frflow.proof.whole

import cats.data.NonEmptyList
import frflow.core.analysis.resolution.{Constrained, Resolved}
import frflow.core.code.Code
import frflow.core.consistency.Consistency
import frflow.core.example.Example
import frflow.core.expr.Exprs
import frflow.core.name.SymbolName
import frflow.proof.obligation.{Discharge, Hyp, Obligation, ObligationName, Prop}

/** Each example checked against the claims (owner §18), `example_<set>_<i>`: for every meaning of the Definitions and
  * Declarations it mentions, the statements constraining them, and those constraining what the code standing in it
  * leaves open (keycloak's `record`, which `storeKeepsState` says), give its fact. A member a method of the code
  * read computes stays as it is stated, taken to be what the method computes, and is replaced through its model
  * lemma where each such member has one (`Modelled`, `lemmas`); where one has none the example is not tried, and
  * shows "not shown" (`Discharge.Untried`): nothing FrFlow has decides it, and Rocq takes a minute to give up
  * on each. Nor is an example about a member run among the calls one schedule gives (`Code.Scheduled`), which
  * only the run of the class says. Tried within a budget: an example
  * the claims do not decide is reported, and nothing else depends on it. An example giving values to provided
  * Definitions is checked against the code only (its values as hypotheses: not planned). The statements at the
  * bottom come first: what the code is held to, in its own terms (`grantWhenNoOverlap` before `grantWhenFree`, which
  * its step gives), is what FrFlow's automation decides an example by. A rule is no hypothesis: Rocq has it of every
  * value as a guard, and its claim says nothing (`NodeModules`). Nor is a parent whose parts are all among them
  * (`Hyp.withoutGiven`). Each is tried with its opposite,
  * `example_<set>_<i>_opposite` (today's `eval_<i>_opposite`): the same statements giving the fact's negation, which
  * Rocq shows only when the claims contradict the example.
  */
object ExampleGoals:
  /** Two minutes on the clock: an example is decided by running the code, in seconds, or else by a search from
    * the claims, which a refuted example is not given.
    */
  val Heartbeats: Int = 120000

  /** In the order of their names (`example_<set>_<i>`), whatever order the sets are read in: Rocq's automation can
    * decide a try near its budget differently after other theorems, so one order makes one outcome.
    */
  def of(r: Resolved, examples: List[Example], lemmas: Set[SymbolName]): List[Obligation] =
    examples.filter(_.givens.isEmpty).sortBy(e => (e.of, e.at)).flatMap(goals(r, _, lemmas))

  private def goals(r: Resolved, e: Example, lemmas: Set[SymbolName]): List[Obligation] =
    val about = Exprs.mentions(e.fact.value).symbols
    val reached = about.flatMap(Consistency.reach(r.theory, _)).distinct
    val stated = (about ++ reached).flatMap(Constrained.statements(r.theory, _)).distinct
      .filter(n => r.theory.node(n).exists(s => s.statement.stated && !s.statement.rule))
    val hyps = Hyp.withoutGiven(r.theory.refinement, stated).sortBy(r.theory.refinement.parts(_).nonEmpty)
    val computed = Modelled.of(r, about)
    def underClaims(fact: Prop) = Modelled.over(computed, about,
      NonEmptyList.fromList(hyps).fold(fact)(hs => Prop.Implies(Hyp.parts(hs.toList), fact)))
    val fact = Prop.Formula(e.fact, Stands.of(r, about) -- computed)
    val tried = if Modelled.missing(computed, lemmas).nonEmpty || scheduled(r, about) then Discharge.Untried
      else Modelled.by(computed, lemmas, Discharge.Attempt(Heartbeats))
    List(
      Obligation(ObligationName.Example(e.of, e.at), underClaims(fact), tried,
        s"${e.name}: what the claims say gives it."),
      Obligation(ObligationName.ExampleOpposite(e.of, e.at), underClaims(Prop.Not(fact)), tried,
        s"${e.name}: what the claims say contradicts it."))

  private def scheduled(r: Resolved, about: List[SymbolName]): Boolean =
    about.exists(s => r.theory.code.attached.get(s).exists(_.code match
      case Code.Scheduled(_, _) => true
      case _                    => false))
