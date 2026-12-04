package frflow.api.fixture

import frflow.*
import frflow.api.*

/** A small FrModel in two versions, for what moves under a decision: a claim refined by one part, and the
  * same with the claim's formula changed (its meaning moves; its part's does not). The service's number is provided
  * where the code runs, so each claim is proven from its parts; `Coded` gives it code.
  */
object Shelf:
  val d = Declaration[BigInt => BigInt]("a number the service gives for another")

  object Before:
    val nonNegative = Node.claim("The service never gives a negative number.")(forall((n: Term[BigInt]) => d(n) >= 0))
    val sameAbove = Node.claim("Above zero, the service gives the number itself.")(
      forall((n: Term[BigInt]) => (n > 0) implies (d(n) === n))).refines(nonNegative)
    val kb = FrModel("Shelf")(nonNegative, sameAbove).defining(d.provided)

  /** `Before` with the service's code, read and proven (how far a number is from zero): its claims are proven of
    * the code, its examples run on it.
    */
  object Coded:
    val magnitude = define { (n: Term[BigInt]) => when(n < 0)((0: Term[BigInt]) - n).otherwise(n) }
    val kb = FrModel("Shelf")(Before.nonNegative, Before.sameAbove).defining(d.define(magnitude))

  /** An example of the service, checked against its claims and its code. */
  class BeforeExamples extends FrFlowExamples(Coded.kb):
    example("one is given itself"):
      d(1) is 1

  /** The same, its code's files governed by a design. */
  object Governed:
    val nonNegative = Node.claim("The service never gives a negative number.")(forall((n: Term[BigInt]) => d(n) >= 0))
    val sameAbove = Node.claim("Above zero, the service gives the number itself.")(
      forall((n: Term[BigInt]) => (n > 0) implies (d(n) === n))).refines(nonNegative)
    val inShelf = Node.design("The service's code is the shelf package.")("src/main/shelf").refines(sameAbove)
    val kb = FrModel("Governed")(nonNegative, sameAbove, inShelf).defining(d.provided)

  val outside = Declaration[BigInt => BigInt]("a number an outside service gives for another")

  /** Proven from what it rests on, every leaf trusted: complete once each node is accepted and checked. */
  object Trusted:
    val aboveMinusOne = Node.claim("The outside service never gives a number below minus one.")(
      forall((n: Term[BigInt]) => outside(n) > -1))
    val nonNegative = Node.assumption("The outside service never gives a negative number.")(
      forall((n: Term[BigInt]) => outside(n) >= 0)).refines(aboveMinusOne)
    val kb = FrModel("Trusted")(aboveMinusOne, nonNegative)

  /** A claim nothing below proves, and no code is checked against: never complete. */
  object Lone:
    val nonNegative = Node.claim("The outside service never gives a negative number.")(
      forall((n: Term[BigInt]) => outside(n) >= 0))
    val kb = FrModel("Lone")(nonNegative)

  /** A claim saying what a Declaration is, its group with no witness (no equation, no bound): its consistency is
    * not proven, so the proof is red (owner §28), whatever else is accepted.
    */
  object Unwitnessed:
    val oddOnes = Node.claim("The outside service gives an odd number for each number.")(
      forall((n: Term[BigInt]) => !(outside(n) === n + n)))
    val kb = FrModel("Unwitnessed")(oddOnes)

  /** `Before` with a part added under the claim: its parts moved, its meaning did not (deciding it again is
    * mechanical once Rocq proves its parts make it).
    */
  object Grown:
    val zeroGivesZero = Node.claim("At zero, the service gives zero.")(d(0) === 0).refines(Before.nonNegative)
    val kb = FrModel("Shelf")(Before.nonNegative, Before.sameAbove, zeroGivesZero)
      .defining(d.provided)

  object After:
    val nonNegative = Node.claim("The service never gives a negative number.")(forall((n: Term[BigInt]) => d(n) > -1))
    val sameAbove = Node.claim("Above zero, the service gives the number itself.")(
      forall((n: Term[BigInt]) => (n > 0) implies (d(n) === n))).refines(nonNegative)
    val kb = FrModel("Shelf")(nonNegative, sameAbove).defining(d.provided)
