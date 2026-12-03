package frflow.project.rocq

import frflow.core.anf.Normalize
import frflow.core.code.{ClassFacts, Datum}
import frflow.dsl.compiled.source.{ReadClasses, ReadSource}
import frflow.project.Live
import frflow.proof.reading.RocqSource
import frflow.proof.rocq.{AnfModule, PrintData}
import java.nio.file.{Files, Path}

/** A class proven as its A-normal form runs: merge sort (`samples.Sorting`). Its code is generated here as a
  * model's is (its tree, its functions, the table and the classes); kept by hand (`resources/rocq/sorting`) are
  * the readings, the class as Rocq functions (`Model.v`), the proof that each call of the code gives what those
  * functions give (`Lemmas.v`), and one property, that what `sort` gives is in ascending order, proven twice:
  * from the functions (`sortedAscends.v`) and from the run of the code alone (`Direct.v`).
  */
class SortingSuite extends munit.FunSuite:
  override val munitTimeout = scala.concurrent.duration.Duration(20, "min")

  private val kept = Path.of("modules/project/src/test/resources/rocq/sorting")
  private val library = Path.of("modules/proof/rocq/FrFlow")
  private val byHand = List("FrFlowGen/Sorting/Readings.v", "Proofs/Sorting/Model.v", "Proofs/Sorting/Int32.v",
    "Proofs/Sorting/Order.v", "Proofs/Sorting/Lemmas.v", "Proofs/Sorting/Direct.v", "Proofs/Sorting/sortedAscends.v")

  private lazy val read: Datum =
    ReadSource.only(classOf[samples.Sorting.MergeSort], _.endsWith("/samples/Sorting.tasty")).map(_._2) match
      case List(tree) => tree
      case others     => fail(s"one file is read for the sample, not ${others.size}")

  /** The code's modules, as `CodeModules` writes a model's. */
  private def generated: List[(String, String)] =
    val known = ReadClasses.of(read, getClass.getClassLoader)
    List("FrFlowGen/Sorting/Code/Sorting.v" ->
        PrintData.file("Code_Sorting", "Sorting, as the tree its TASTy holds.", read),
      "FrFlowGen/Sorting/Code/Functions.v" -> AnfModule(Normalize(List(read))),
      "FrFlowGen/Sorting/Code.v" -> together(known))

  private def together(known: ClassFacts): String =
    val texts = (names: List[String]) => names.map(n => s"\"$n\"").mkString("[", "; ", "]")
    s"""From Stdlib Require Import String List.
       |Require Import FrFlow.Scala.Tree FrFlow.Scala.Table FrFlow.Code.Conforms.
       |Require FrFlow.Code.Anf.
       |Require Import FrFlowGen.Sorting.Code.Functions.
       |Require Import FrFlowGen.Sorting.Code.Sorting.
       |Import ListNotations.
       |Open Scope string_scope.
       |
       |Definition Code_files : list tree := [Code_Sorting].
       |Definition Code_table : table := Eval vm_compute in build Code_files.
       |Definition Code_classes : classes :=
       |  Classes ${texts(known.identities)} ${texts(known.throwables)} ${texts(known.functions)}
       |    ${texts(known.heirs)} ${texts(known.objects)} (Anf.bodies Code_table Code_functions).
       |Definition Code_run := run Code_classes.
       |#[global] Hint Unfold Code_run : frflow_code.
       |""".stripMargin

  /** The files of FrFlow's library the texts import, and those they import in turn, each after what it imports. */
  private def over(texts: List[String]): List[String] =
    def needs(src: String): List[String] =
      RocqSource.imports(src).collect { case s"FrFlow.$name" => name.replace('.', '/') }
    def visit(done: List[String], name: String): List[String] =
      if done.contains(name) then done
      else needs(Files.readString(library.resolve(s"$name.v"))).foldLeft(done)(visit) :+ name
    texts.flatMap(needs).foldLeft(List.empty[String])(visit)

  test("the sample's code is all normalised") {
    assertEquals(Normalize(List(read))(frflow.core.anf.Closures).refused, Nil)
  }

  test("Rocq checks the model against the run of the code, and the property both ways".tag(Live)) {
    val files = generated ++ byHand.map(file => file -> Files.readString(kept.resolve(file)))
    assertEquals(ThreadsRocq.failing(files, over(files.map(_._2))), None)
  }
