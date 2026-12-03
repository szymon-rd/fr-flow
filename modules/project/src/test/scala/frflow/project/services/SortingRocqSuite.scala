package frflow.project.services

import frflow.eval.run.OnCode
import frflow.eval.sorting.{SortingExamples, SortingModel}
import frflow.project.{Live, Ported, Projects}
import frflow.proof.obligation.ObligationName
import frflow.proof.verdict.ObligationStatus
import scala.annotation.experimental
import scala.concurrent.duration.*

/** A class whose methods call themselves and take lists apart (merge sort), checked by Rocq end to end. No define
  * says what such a member gives: its claim is asked of the code read alone, and proven of it by hand
  * (`modules/testing/src/test/rocq/Proofs/Sorting`), once through functions written by hand and proven to be what
  * the code computes, once from the run of the code with no function named.
  */
@experimental class SortingRocqSuite extends munit.CatsEffectSuite:
  override val munitIOTimeout: Duration = 30.minutes

  test("the claim on merge sort is proven of the code read".tag(Live)) {
    val examples = SortingExamples().elaborated.fold(e => throw AssertionError(e.toString), identity)
    val elaborated = Projects.elaborated(SortingModel.model)
    Ported.run(elaborated, examples, Ported.ofTests(elaborated.theory.name.value)).map { r =>
      assertEquals(Ported.unproven(r), Map.empty, Ported.table(r))
      assertEquals(r.computed.examples.map(_._2).distinct, List(OnCode.Holds))
      examples.foreach(e => assertEquals(r.wholeCheck.flatMap(_.results.find(_.name ==
        ObligationName.Example(e.of, e.at))).map(_.status), Some(ObligationStatus.Shown), e.name))
    }
  }
