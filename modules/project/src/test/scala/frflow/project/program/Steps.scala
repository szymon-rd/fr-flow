package frflow.project.program

import frflow.*

/** A small FrModel for the shell's suites: a step whose one part fixes the answer only above zero, so a case below
  * it refutes it (`nonNegative` from `sameAbove`).
  */
object Steps:
  val d = Declaration[BigInt => BigInt]("a number the service gives for another")
  val nonNegative = Node.claim("The service never gives a negative number.")(forall((n: Term[BigInt]) => d(n) >= 0))
  val sameAbove = Node.claim("Above zero, the service gives the number itself.")(
    forall((n: Term[BigInt]) => (n > 0) implies (d(n) === n))).refines(nonNegative)
  val steps = FrModel("Steps")(nonNegative, sameAbove)
