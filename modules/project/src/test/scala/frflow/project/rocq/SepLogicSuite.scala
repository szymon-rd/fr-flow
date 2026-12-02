package frflow.project.rocq

import java.nio.file.{Files, Path}

/** The separation logic over the machine (`modules/proof/rocq/FrFlow/Sep`): the machine's threads as a language
  * of Iris, a rule for each of its operations proven from what the machine says the operation does, the rules for
  * a step of a statement and for a call of the code, and the theorem that takes a proof in the logic to every run
  * of the machine, of which none goes wrong or has a data race. Then proofs in it of statements read from code:
  * `Account.deposit` of the sample classes (`Deposit.v`) and the proofs of `docs/SEP-TUTORIAL.md` (`Tutorial.v`),
  * over the statements `StagedSuite` keeps. It needs Iris (`bin/setup-iris.sh`), and is left out where Rocq does
  * not find it.
  */
class SepLogicSuite extends munit.FunSuite:
  override val munitTimeout = scala.concurrent.duration.Duration(30, "min")

  private val library = List("Base", "Executions", "Jvm/Prog", "Jvm/Machine", "Jvm/Races", "Scala/Tree",
    "Scala/Program", "Scala/Table", "Scala/Equal", "Scala/Value", "Scala/Meaning", "Scala/Jdk", "Scala/Library",
    "Code/Outside", "Code/Conforms", "Code/Classes", "Code/Prims", "Code/Ir", "Rules/Walk", "Sep/Lang", "Sep/Wp",
    "Sep/Rules", "Sep/Adequacy", "Sep/Code")

  private def kept(name: String): String =
    Files.readString(Path.of("modules/project/src/test/resources/rocq").resolve(name))

  test(("Rocq checks the logic: each operation's rule from its step, the rules of statements, adequacy, and a " +
      "proof of a statement read from code").tag(Rocq)) {
    assume(ThreadsRocq.hasIris, "Iris is not installed: bin/setup-iris.sh")
    val proven = List("Samples/Statements.v" -> kept("Samples.v"), "Samples/Deposit.v" -> kept("Deposit.v"),
      "Samples/Tutorial.v" -> kept("Tutorial.v"))
    assertEquals(ThreadsRocq.failing(proven, library), None)
  }
