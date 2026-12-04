package frflow.wire

import frflow.core.expr.{Side, Value}
import frflow.core.name.{CtorName, NodeId}
import frflow.decision.content.{Content, FieldValue}
import frflow.proof.obligation.{ObligationName, TryKind}
import frflow.proof.verdict.{ObligationStatus, Result}
import frflow.wire.snapshot.{FieldRow, ObligationRow, Rows}

/** The one mapping from the domain to the snapshot's rows writes each value as the export says. */
class RowsSuite extends munit.FunSuite:
  test("a content's fields keep their order and their shape") {
    val c = Content(List("statement" -> FieldValue.Text("s"), "parts" -> FieldValue.Texts(List("A")),
      "sources" -> FieldValue.Record(List("store" -> "Store.scala"))))
    assertEquals(Rows.content(c), List("statement" -> FieldRow.Text("s"), "parts" -> FieldRow.Texts(List("A")),
      "sources" -> FieldRow.Record(List("store" -> "Store.scala"))))
  }

  test("a value is shown as an example shows it") {
    val oak = Value.Data(CtorName("Room"), List(Value.Str("Oak"), Value.Num(4)))
    assertEquals(Rows.shown(Value.Many(List(oak, Value.Maybe(None)))), "List(Room(\"Oak\", 4), None)")
    assertEquals(Rows.shown(Value.Pairs(List(Value.Num(1) -> Value.Inject(Side.Error, Value.Unit)))),
      "Map(1 -> Left(()))")
  }

  test("an obligation is named as Rocq names it, with its status as written today") {
    val r = Result(ObligationName.Tried(TryKind.Needed(NodeId("Free"))), ObligationStatus.NotShown, Nil)
    assertEquals(Rows.obligation(r, "theorem needed_Free : …"),
      ObligationRow("needed_Free", "not-shown", "theorem needed_Free : …"))
  }
