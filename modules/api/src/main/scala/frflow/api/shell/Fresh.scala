package frflow.api.shell

import cats.Parallel
import cats.effect.{Async, Ref}
import cats.syntax.all.*
import frflow.project.check.CheckProgram
import frflow.project.pipeline.{Analysis, Recorded}

/** The analysis an acceptance is decided on: every node checked by Rocq afresh by this process, since what is
  * recorded on disk (`checks.json`) may have been written by anyone; what this process found is reused while every
  * check of it is current (nothing it depends on moved).
  */
private[api] final class Fresh[F[_]: Async: Parallel](s: Session[F], found: Ref[F, Option[Recorded]]):
  def analysis: F[Analysis] = s.analysis.flatMap(a =>
    found.get.map(_.map(a.withRecorded).filter(current)).flatMap(_.fold(again(a))(_.pure[F])))

  private def again(a: Analysis): F[Analysis] =
    for
      prover       <- s.prover(a)
      (_, checked) <- s.guarded(CheckProgram(s.ports.files, prover, s.code)(a.withRecorded(Recorded.none), None))
      _            <- found.set(Some(checked.inputs.recorded))
    yield checked

  /** Each node Rocq is asked anything of checked, and the theory's check current (or none made), under the records
    * given.
    */
  private def current(b: Analysis): Boolean =
    b.obligations.forall(o => b.current(o.node).isDefined) &&
      b.inputs.recorded.checks.whole.forall(_ => b.wholeCheck.isDefined)
