package frflow.project.program

import cats.effect.IO
import cats.syntax.all.*
import frflow.core.name.RelPath
import frflow.project.Projects
import frflow.project.check.CheckProgram
import frflow.project.pipeline.Analysis
import frflow.project.port.RunCode
import frflow.project.port.memory.ScriptedProver
import frflow.proof.prover.ast.ModuleName
import frflow.proof.verdict.{ObligationStatus, ProverRun}

/** The theory's own check on the link shortener, Rocq scripted and the project in memory: what is asked of the
  * theory as a whole is of members the code is read for, so it is met through their model lemmas.
  */
class WholeCheckSuite extends munit.CatsEffectSuite:
  /** The shared lemmas with one that says what each member of the shortener computes. */
  private val lemmas: Map[RelPath, String] = Map(RelPath.fromIdentifiers("rocq", "Proofs/Shortener/Lemmas.v") ->
    List("resolve", "remove", "shorten").map(m => s"Lemma Lemmas_Model_shortener_$m : True.\nProof.\n  auto.\nQed.\n")
      .mkString("\n"))

  /** What the check records of the theory as a whole, apart from what a try did not show. */
  private def whole(files: Map[RelPath, String])(say: Analysis => ModuleName => ProverRun)
      : IO[List[ObligationStatus]] =
    for
      p    <- Projects.inMemory(files)
      a    <- Projects.analysed(p, Projects.links, Projects.linksExamples)
      lake <- ScriptedProver[IO](say(a), installed = true)
      out  <- CheckProgram(p.files, lake, RunCode.inline[IO])(a, None)
    yield out._2.inputs.recorded.checks.whole.toList.flatMap(_.results).map(_.status)
      .filterNot(_ == ObligationStatus.NotShown).distinct

  private def proving(a: Analysis): ModuleName => ProverRun = Scripted(a, Set.empty, Set.empty).answer

  /** Rocq's report with no audit (`Print Assumptions`) in it. */
  private def unaudited(r: ProverRun): ProverRun = r match
    case ProverRun.Built(o)  => ProverRun.Built(o.linesIterator.filterNot(_.startsWith("assumes ")).mkString("\n"))
    case ProverRun.Failed(o) => ProverRun.Failed(o.linesIterator.filterNot(_.startsWith("assumes ")).mkString("\n"))
    case other               => other

  test("the theory's own check proves what Rocq audited, and nothing it did not") {
    val audited = whole(lemmas)(proving)
    val not = whole(lemmas)(a => m =>
      if m == a.lowering.layout.whole then unaudited(proving(a)(m)) else proving(a)(m))
    (audited, not).mapN((yes, no) =>
      assertEquals(List(yes, no), List(List(ObligationStatus.Proven), List(ObligationStatus.Unchecked))))
  }

  test("with no model lemma of the members the code is read for, a condition is not shown possible: it stays open") {
    whole(Map.empty)(proving).map(assertEquals(_, List(ObligationStatus.Open)))
  }

  test("model lemmas Rocq does not accept meet nothing: what rests on them stays open") {
    whole(lemmas)(a => m =>
      if m == a.lowering.layout.lemmas then ProverRun.Failed("") else proving(a)(m))
      .map(assertEquals(_, List(ObligationStatus.Open)))
  }
