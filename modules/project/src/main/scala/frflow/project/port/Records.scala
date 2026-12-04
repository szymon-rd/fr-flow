package frflow.project.port

import cats.Monad
import cats.syntax.all.*
import frflow.core.name.RelPath
import frflow.project.pipeline.Recorded
import frflow.project.port.ProjectFiles
import frflow.proof.verdict.Checks
import frflow.wire.check.ChecksFile
import frflow.wire.file.{FileFormat, Files}

/** The records under `.frflow/` that runs keep: the checks (derived, not committed: one that does not read is as
  * none, and is made again).
  */
object Records:
  def read[F[_]: Monad](files: ProjectFiles[F]): F[Recorded] =
    load(files, ChecksFile.format).map(c => Recorded(c.getOrElse(Checks.none)))

  def writeChecks[F[_]](files: ProjectFiles[F], checks: Checks): F[Boolean] = write(files, ChecksFile.format, checks)

  def path(f: FileFormat[?]): RelPath = RelPath.parse(f.file).getOrElse(RelPath.fromIdentifiers(".frflow", f.file))

  private def load[F[_]: Monad, A](files: ProjectFiles[F], f: FileFormat[A]): F[Option[A]] =
    files.read(path(f)).map(_.flatMap(Files.read(f, _).toOption))

  private def write[F[_], A](files: ProjectFiles[F], f: FileFormat[A], a: A): F[Boolean] =
    files.writeIfChanged(path(f), Files.print(f, a))
