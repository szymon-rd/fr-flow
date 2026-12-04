package frflow.eval.prices

import frflow.core.analysis.Validate
import scala.annotation.experimental

/** A structure with no class, known by an assumption: the class that holds it is not read yet, and said so. */
@experimental class TrustedPricesSuite extends munit.FunSuite:
  test("a basket over a price list that is only assumed of is refused: its state is not read from the code") {
    val elaborated = TrustedPricesModel.model.elaborated.fold(es => fail(es.toChain.toList.mkString("; ")), identity)
    assertEquals(Validate(elaborated).fold(_.toChain.toList.map(_.toString), _ => Nil),
      List("MemberNotRead(basket_add,Data(Basket))", "MemberNotRead(basket_due,Data(Basket))"))
  }
