package frflow.project.services

import frflow.eval.agree.{AgreeExamples, AgreeModel, AgreeSuite}
import frflow.eval.run.OnCode
import frflow.project.{Live, Ported, Projects}
import frflow.project.pipeline.Analysis
import frflow.proof.obligation.{ObligationName, Prop}
import frflow.proof.verdict.ObligationStatus
import scala.annotation.experimental
import scala.concurrent.duration.*

/** What Rocq decides of the examples of `AgreeExamples`: each is a member of a class run on drawn inputs, stated as
  * the result and the state the JVM gave. An example of members the code is read for is asked of the code as it
  * runs, and Rocq decides it only through the members' model lemmas (`Proofs/Agree/Lemmas.v`): with them it shows
  * the example and not its opposite, and of a result the class does not give the opposite and not the example;
  * without them it shows neither. An example of no such member is decided by running the generated definitions.
  */
@experimental class AgreeRocqSuite extends munit.CatsEffectSuite:
  override val munitIOTimeout: Duration = 60.minutes

  private type Shown = (String, Boolean, Option[ObligationStatus], Option[ObligationStatus])

  /** Whether Rocq can decide the statement: it is of no member the code is read for, or each has its model lemma. */
  private def decided(r: Analysis, name: ObligationName): Boolean =
    r.whole.find(_.name == name).exists { o =>
      o.goal match
        case Prop.OfCode(_, _) => o.discharge.modelled.nonEmpty
        case _                 => true
    }

  private def statuses(written: frflow.dsl.example.FrFlowExamples) =
    val examples = written.elaborated.fold(e => throw AssertionError(e.toString), identity)
    Ported.run(Projects.elaborated(AgreeModel.model), examples, Ported.ofTests("Agree")).map { r =>
      val whole = r.wholeCheck.toList.flatMap(_.results)
      def status(name: ObligationName) = whole.find(_.name == name).map(_.status)
      val shown: List[Shown] = examples.map { e =>
        val name = ObligationName.Example(e.of, e.at)
        (e.name, decided(r, name), status(name), status(ObligationName.ExampleOpposite(e.of, e.at)))
      }
      (r, shown)
    }

  private val notShown = Option(ObligationStatus.NotShown)

  test("Rocq shows what the JVM gives of every member it can decide, and nothing of the others".tag(Live)) {
    statuses(AgreeExamples()).map { (r, shown) =>
      assertEquals(Ported.unproven(r), Map.empty, Ported.table(r))
      assertEquals(r.computed.examples.map(_._2).distinct, List(OnCode.Holds))
      assert(shown.exists(_._2), "no example is decided")
      assertEquals(shown.filterNot((_, can, is, opposite) =>
        is == (if can then Option(ObligationStatus.Shown) else notShown) && opposite == notShown), Nil)
    }
  }

  test("a result the class does not give is not shown by Rocq, and its opposite is where Rocq can decide".tag(Live)) {
    statuses(AgreeSuite.Wrong()).map { (_, shown) =>
      assertEquals(shown.filterNot((_, can, is, opposite) =>
        is == notShown && opposite == (if can then Option(ObligationStatus.Shown) else notShown)), Nil)
    }
  }
