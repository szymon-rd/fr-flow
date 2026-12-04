package whole

import frflow.*
import frflow.eval.term.Semantics
import frflow.eval.run.{ExampleRun, OnCode}
import frflow.testing.Shelf

/** The examples' code as production and the examples run it, from the FrModel alone: every example checked
  * against the code (`ExampleRun`), and a Definition's code as plain code calls it (`knowledge.code`).
  */
class OnCodeSuite extends munit.FunSuite:
  private def onCode(written: FrFlowExamples): List[(String, OnCode)] =
    val e = Theories.elaborated(written.knowledge)
    val run = ExampleRun(Semantics(e), e.theory)
    written.elaborated.fold(es => fail(es.iterator.mkString), identity).map(x => x.name -> run.of(x))

  test("every example that gives the values it reads holds of the code it is about") {
    onCode(links.LinksExamples()).foreach((name, verdict) => assertEquals(verdict, OnCode.Holds, name))
  }

  test("an example reading a provided value it does not give: no Scala value, it is checked in Rocq only") {
    val open = new FrFlowExamples(Shelf.kb):
      example("the length asked is never negative"):
        (Shelf.minPages >= BigInt(0)) is true
    assertEquals(onCode(open).map(_._2), List(OnCode.NotEvaluated(frflow.eval.EvalError.Unbound(Shelf.minPages.name))))
  }

  test("an example the code does not meet fails on it") {
    val wrong = new FrFlowExamples(Shelf.kb):
      example("a short book is picked", Shelf.minPages := BigInt(100)):
        Shelf.picks(List(Shelf.Book("Short", 10)), 1) is List(Shelf.Book("Short", 10))
    assertEquals(onCode(wrong).map(_._2), List(OnCode.Fails))
  }

  test("knowledge.code: a Definition's plain code over the values given, as production calls it") {
    val picks = Shelf.kb.code(Shelf.picks)(Shelf.minPages := BigInt(100))
    assertEquals(picks(List(Shelf.Book("Long", 300), Shelf.Book("Short", 10)), 2), List(Shelf.Book("Long", 300)))
  }

  test("knowledge.code: a value given wins, and a Definition with no meaning given none is refused") {
    assertEquals(Shelf.kb.code(Shelf.minPages)(Shelf.minPages := BigInt(7)), BigInt(7))
    intercept[IllegalArgumentException](Shelf.kb.code(Shelf.minPages)())
  }
