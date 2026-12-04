package frflow.eval.run

import frflow.core.code.Values
import frflow.core.Elaborated
import frflow.eval.{Fn, ScalaValue}
import frflow.eval.term.Semantics

/** The values a call reads, made without asking for what FrFlow can build: a Definition given its meaning by a proven
  * define (crm's `expire`, keycloak's `step`) is its define, run by the evaluator.
  */
class WiringSuite extends munit.FunSuite:
  private val theory = Echo.theory(Echo.same)
  private val wiring = Wiring(Semantics(Elaborated(theory, Map.empty, Nil)), theory)

  test("a Definition whose meaning is a proven define is wired as its define") {
    val echo = wiring.values(Values.none).get(Echo.op)
    val called = echo.collect { case f: AnyRef => Fn.call(f, List(ScalaValue("hi"))) }
    assertEquals(called, Some(ScalaValue("hi")))
  }
