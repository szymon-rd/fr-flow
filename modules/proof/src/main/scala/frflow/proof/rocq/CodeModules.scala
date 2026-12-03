package frflow.proof.rocq

import frflow.core.code.{ClassFacts, ReadUnit}
import frflow.core.anf.Normalize
import frflow.proof.layout.Lowering
import frflow.proof.prover.ast.*

/** The code a model's execution is of (`Code.Executing`), or its structures' members are methods of
  * (`Code.Computed`), as Rocq: a module for each file read, holding its tree, and `Code`: the files together, the
  * table of what they define, and, of a model with an execution, what it is for one to be of the code
  * (`FrFlow.Code.Conforms`). Every statement that binds the execution takes that as a hypothesis (`Lowering`).
  */
object CodeModules:
  def of(l: Lowering): List[ProverModule] = l.resolved.theory.code.read match
    case Nil => Nil
    case us  => (us.map(unit(l, _)) :+ raw(l, functions(l), AnfModule(Normalize(us.map(_.tree))))) :+
      raw(l, l.layout.code, together(l, us))

  /** The module of the code's functions, in A-normal form (`core.anf.Normalize`). */
  def functions(l: Lowering): ModuleName = l.layout.codeUnit("Functions")

  /** The names that module gives the classes and the methods of the code read. */
  def names(l: Lowering): CodeNames = l.resolved.theory.code.read match
    case Nil => CodeNames(Nil)
    case us  => CodeNames.ofCode(Normalize(us.map(_.tree)))

  private def raw(l: Lowering, name: ModuleName, text: String): ProverModule =
    ProverModule(name, Nil, Preamble.generated, Names.path(l.kb.value), Nil, List(Decl.Rocq(text)))

  private def tree(u: ReadUnit): String = s"Code_${u.name}"

  private def unit(l: Lowering, u: ReadUnit): ProverModule =
    raw(l, l.layout.codeUnit(u.name), PrintData.file(tree(u), s"${u.name}, as the tree its TASTy holds.", u.tree))

  /** What is known of the classes the files mention, from their class files. */
  private def classes(us: List[ReadUnit]): String =
    val known = us.map(_.classes).foldLeft(ClassFacts.none)(_ ++ _)
    val texts = (names: List[String]) => names.map(n => s"\"$n\"").mkString("[", "; ", "]")
    s"""(** What is known of the classes they mention, from their class files: the classes of the JDK whose
       |    objects are known by their identity, the classes of what is thrown, the method a function is
       |    called by where it is taken as an interface, the classes outside the JDK below a class known
       |    by its identity, and the classes above a Scala object the code names. *)
       |Definition Code_classes : classes :=
       |  Classes ${texts(known.identities)}
       |    ${texts(known.throwables)}
       |    ${texts(known.functions)}
       |    ${texts(known.heirs)}
       |    ${texts(known.objects)}
       |    (Anf.bodies Code_table Code_functions).
       |
       |(** What a call runs: the function the code has for it, step after step. *)
       |Definition Code_run := run Code_classes.
       |#[global] Hint Unfold Code_run : frflow_code.""".stripMargin

  private def requires(l: Lowering, us: List[ReadUnit]): String =
    val logical = (u: ReadUnit) => RocqProject.logical(l.layout.codeUnit(u.name))
    s"""${if executes(l) then "From FrFlow Require Import Executions.\n" else ""}From Stdlib Require Import String List.
       |Require Import FrFlow.Scala.Tree FrFlow.Scala.Table FrFlow.Code.Conforms.
       |Require FrFlow.Code.Anf.
       |Require Import ${RocqProject.logical(functions(l))}.
       |${us.map(u => s"Require Import ${logical(u)}.").mkString("\n")}
       |Import ListNotations.
       |Open Scope string_scope.""".stripMargin

  private def together(l: Lowering, us: List[ReadUnit]): String =
    s"""${requires(l, us)}
       |
       |(** The files of the code read. *)
       |Definition Code_files : list tree := [${us.map(tree).mkString("; ")}].
       |
       |(** What they define. *)
       |Definition Code_table : table := Eval vm_compute in build Code_files.
       |
       |${classes(us)}${if executes(l) then runs else ""}""".stripMargin

  /** Whether a word of the model is an execution of the code: a statement that binds it takes `Code_runs`. */
  private def executes(l: Lowering): Boolean = l.resolved.theory.code.executes

  private val runs: String =
    """|
       |
       |(** The execution is one of the code. *)
       |Definition Code_runs (history : Z -> Event) : Prop :=
       |  runs Code_table Code_classes history.""".stripMargin
