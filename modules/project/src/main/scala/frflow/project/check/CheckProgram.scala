package frflow.project.check

import cats.effect.Clock
import cats.{MonadThrow, Parallel}
import cats.syntax.all.*
import frflow.core.name.NodeId
import frflow.project.pipeline.Analysis
import frflow.project.port.{FrFlowError, ProjectFiles, Prover, Records, RunCode}
import frflow.proof.verdict.{CheckStatus, Checks, NodeCheck}

/** `check`: the Rocq that changed written, then the nodes checked level by level (parts first, a level's nodes side
  * by side), each kept as recorded while its check is current (its key the node's now, its parts as proven as when
  * it was made), and beside them the theory's own check unless current (it reads no node's check, so it
  * waits for none); the checks recorded (`checks.json`). With `only`, that node is checked whatever its record.
  * Refused while a `.v` file other than a node's proof sits under `rocq/Proofs/` (`FrFlowError.StrayProofs`).
  * Asks only `MonadThrow`, `Parallel` and `Clock`; tested against a scripted `Prover` and memory.
  */
final class CheckProgram[F[_]: MonadThrow: Parallel: Clock](files: ProjectFiles[F], prover: Prover[F],
    code: RunCode[F]):
  private val nodes = NodeChecker(prover, files, Refutations(code))

  /** The nodes checked, in order, and the analysis with every check recorded. */
  def apply(a: Analysis, only: Option[NodeId]): F[(List[NodeCheck], Analysis)] =
    run(a, only, (_, _, _) => MonadThrow[F].unit)

  /** As `apply`, `started` told of each level before it is checked: its number from one, how many there are, and its
    * nodes.
    */
  def run(a: Analysis, only: Option[NodeId], started: (Int, Int, List[NodeId]) => F[Unit])
      : F[(List[NodeCheck], Analysis)] =
    val levels = CheckPlan.levels(a, only)
    for
      _     <- refused(a, only)
      _     <- Render(files)(a)
      both  <- (levelled(a, levels, only, started),
                 a.wholeCheck.fold(WholeChecker(prover)(a))(w => w.some.pure[F])).parTupled
      (done, whole) = both
      checks = Checks(a.inputs.recorded.checks.nodes.filter((id, _) => a.decided.theory.node(id).isDefined) ++ done,
                 whole)
      _     <- Records.writeChecks(files, checks)
    yield (levels.flatten.flatMap(done.get).filterNot(c => a.current(c.node).contains(c)),
      a.withRecorded(a.inputs.recorded.copy(checks = checks)))

  /** The nodes checked level by level, a level's nodes side by side. */
  private def levelled(a: Analysis, levels: List[List[NodeId]], only: Option[NodeId],
      started: (Int, Int, List[NodeId]) => F[Unit]): F[Map[NodeId, NodeCheck]] =
    levels.zipWithIndex.foldLeftM(Map.empty[NodeId, NodeCheck]) { case (done, (level, i)) =>
      started(i + 1, levels.size, level) >>
        level.parTraverse(n => kept(a, n, done, only).fold(nodes(a, n, parts(a, n, done)))(_.pure[F]))
          .map(done ++ _.map(c => c.node -> c))
    }

  /** Why no check runs: no Rocq; a node named that the model does not have; a stray proof file. */
  private def refused(a: Analysis, only: Option[NodeId]): F[Unit] =
    prover.available.ifM(MonadThrow[F].unit, MonadThrow[F].raiseError(FrFlowError.NoProver)) >>
      only.filterNot(a.decided.theory.node(_).isDefined)
        .traverse_(id => MonadThrow[F].raiseError[Unit](FrFlowError.UnknownNode(id))) >>
      MonadThrow[F].raiseError[Unit](FrFlowError.StrayProofs(a.inputs.proofs.strays))
        .whenA(a.inputs.proofs.strays.nonEmpty)

  /** Its current check, kept while its parts are as proven as when it was made. */
  private def kept(a: Analysis, n: NodeId, done: Map[NodeId, NodeCheck], only: Option[NodeId]): Option[NodeCheck] =
    a.current(n).filter(c => !only.contains(n) && c.status != CheckStatus.Waiting &&
      !(c.status == CheckStatus.Proven && parts(a, n, done).exists(_ != CheckStatus.Proven)))

  /** Its parts' statuses: of this run, or as recorded and current. */
  private def parts(a: Analysis, n: NodeId, done: Map[NodeId, NodeCheck]): List[CheckStatus] =
    a.decided.theory.refinement.parts(n).filter(p => a.obligations.exists(_.node == p))
      .map(p => done.get(p).orElse(a.current(p)).fold(CheckStatus.Unchecked)(_.status))
