package frflow.project.rocq

import frflow.proof.reading.RocqSource
import java.nio.file.{Files, Path}
import java.util.concurrent.Executors
import scala.concurrent.{Await, ExecutionContext, Future}
import scala.concurrent.duration.Duration
import scala.sys.process.{Process, ProcessLogger}

/** Rocq on generated files: the files of FrFlow's library they are over (`modules/proof/rocq/FrFlow`), then the
  * files, each compiled after those it imports, as many at once as the machine has processors but one.
  */
object ThreadsRocq:
  private val library = Path.of("modules/proof/rocq/FrFlow")
  private val command: Seq[String] = sys.env.getOrElse("FRFLOW_ROCQ", "rocq compile").split(' ').toSeq
  private val jobs: Int = (Runtime.getRuntime.availableProcessors - 1).max(1)

  /** A file's failure: the file, with what Rocq said. */
  private type Failed = Option[(String, String)]

  /** Whether Rocq finds Iris (`bin/setup-iris.sh` installs it): the logic of `FrFlow/Sep` is written in it. */
  lazy val hasIris: Boolean =
    failing(List("Probe/Iris.v" -> "From iris.proofmode Require Import proofmode.\n"), Nil).isEmpty

  /** The files of the library named in `over`, then `files` (each by its path, `Ox/Tree/All.v`, its first directory
    * its logical root), compiled in a directory of their own, each once the files before it that it imports are:
    * the first that fails, with what Rocq said.
    */
  def failing(files: List[(String, String)], over: List[String]): Option[(String, String)] =
    failingTogether(files, over, Nil)

  /** As `failing`; then the files of `together`, each over all of those and none over another, compiled at once:
    * the first that fails.
    */
  def failingTogether(files: List[(String, String)], over: List[String], together: List[(String, String)])
      : Option[(String, String)] =
    val in = Files.createTempDirectory("frflow-threads")
    val all = over.map(f => s"FrFlow/$f.v" -> Files.readString(library.resolve(s"$f.v"))) ++ files
    val roots = all.map(_._1.takeWhile(_ != '/')).distinct.flatMap(root => Seq("-Q", root, root))
    def one(file: String, text: String): Failed =
      Files.createDirectories(in.resolve(file).getParent)
      Files.writeString(in.resolve(file), text)
      compiled(in, roots, file).map(file -> _)
    val pool = Executors.newFixedThreadPool(jobs)
    given ExecutionContext = ExecutionContext.fromExecutor(pool)
    try
      inOrder(all, one).orElse(together.map((file, text) => Future(one(file, text)))
        .map(Await.result(_, Duration.Inf)).collectFirst { case Some(failed) => failed })
    finally pool.shutdown()

  /** Each file compiled once those it imports are (a file imports only files before it); one that imports a file
    * that failed is not compiled, and fails as that one did. The first in the order given that fails.
    */
  private def inOrder(all: List[(String, String)], one: (String, String) => Failed)(using ExecutionContext): Failed =
    val started = all.foldLeft(Map.empty[String, Future[Failed]]) { case (done, (file, text)) =>
      val imported = Future.sequence(RocqSource.imports(text).flatMap(done.get))
      done.updated(file.stripSuffix(".v").replace('/', '.'), imported.flatMap(_.flatten.headOption.fold(
        Future(one(file, text)))(failed => Future.successful(Some(failed)))))
    }
    all.map((file, _) => Await.result(started(file.stripSuffix(".v").replace('/', '.')), Duration.Inf))
      .collectFirst { case Some(failed) => failed }

  /** `rocq compile` on one file of `in`: what it says, if it fails. */
  private def compiled(in: Path, roots: Seq[String], file: String): Option[String] =
    val out = StringBuilder()
    def keep(line: String): Unit = { val _ = out.synchronized(out.append(line).append('\n')) }
    val code = Process(command ++ Seq("-q") ++ roots ++ Seq(file), in.toFile).!(ProcessLogger(keep, keep))
    Option.when(code != 0)(out.toString)
