package frflow.eval.run

import frflow.core.Elaborated
import frflow.core.example.Example
import frflow.core.vocab.Define
import frflow.eval.term.Semantics

/** An example checked against the code (owner §18): its fact evaluated with `echo` given its define. */
class ExampleRunSuite extends munit.FunSuite:
  private def onCode(code: Define): OnCode =
    val theory = Echo.theory(code)
    ExampleRun(Semantics(Elaborated(theory, Map.empty, Nil)), theory)
      .of(Example("echoes hi", Nil, Echo.example, "Echo", 0))

  test("an example the code meets holds of the code; one it does not, fails") {
    assertEquals(onCode(Echo.same), OnCode.Holds)
    assertEquals(onCode(Echo.wrong), OnCode.Fails)
  }
