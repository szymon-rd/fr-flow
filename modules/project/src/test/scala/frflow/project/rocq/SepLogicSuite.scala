package frflow.project.rocq

/** The separation logic over the machine (`modules/proof/rocq/FrFlow/Sep`): the machine's threads as a language
  * of Iris, a rule for each of its operations proven from what the machine says the operation does, the rules for
  * a step of a statement and for a call of the code, and the theorem that takes a proof in the logic to every run
  * of the machine, of which none goes wrong or has a data race. It needs Iris (`bin/setup-iris.sh`), and is left
  * out where Rocq does not find it.
  */
class SepLogicSuite extends munit.FunSuite:
  override val munitTimeout = scala.concurrent.duration.Duration(30, "min")

  private val library = List("Base", "Executions", "Jvm/Prog", "Jvm/Machine", "Jvm/Races", "Scala/Tree",
    "Scala/Program", "Scala/Table", "Scala/Equal", "Scala/Value", "Scala/Meaning", "Scala/Jdk", "Scala/Library",
    "Code/Outside", "Code/Conforms", "Code/Prims", "Code/Ir", "Sep/Lang", "Sep/Wp", "Sep/Rules", "Sep/Adequacy",
    "Sep/Code")

  test("Rocq checks the logic: each operation's rule from its step, the rules of statements, and adequacy".tag(Rocq)) {
    assume(ThreadsRocq.hasIris, "Iris is not installed: bin/setup-iris.sh")
    assertEquals(ThreadsRocq.failing(Nil, library), None)
  }
