package frflow.proof.rocq

import frflow.core.anf.{AnfFunction, Closures, Code, FunctionKind, Normalized, OutsideCalls, Sym}
import frflow.core.code.Datum

/** Code in A-normal form as one Rocq file of data (`FrFlow/Code/Anf.v`): the definitions closures hold in place
  * of their trees, each function, `Code_functions`, which gives a function by what is called, and the definitions
  * from outside the code calls, with the proof that the library takes their arguments as the code gives them.
  * Each part is one interpretation of the code: `Closures`, `RocqAnf`, `OutsideCalls`.
  */
object AnfModule:
  private val header =
    """From Stdlib Require Import String List ZArith.
      |Require Import FrFlow.Jvm.Machine.
      |Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
      |Require Import FrFlow.Code.Anf.
      |Require FrFlow.Code.Prims.
      |Import ListNotations.
      |Open Scope string_scope.""".stripMargin

  def apply(code: Code): String =
    val stubs = Closures.of(code).zipWithIndex.map((d, i) => d -> s"stub_${i + 1}")
    val printer = RocqAnf(stubs.toMap)
    val printed = code(printer)
    val closures = stubs.map((d, name) => s"Definition $name : tree :=\n${PrintData(d, 2)}.").mkString("\n\n")
    val functions = printed.functions.map(function(_, printer)).mkString("\n\n")
    List(left(printed), header, closures, functions, table(printed.functions), outside(OutsideCalls.of(code)))
      .filter(_.nonEmpty).mkString("\n\n") + "\n"

  /** What was not normalised, and why: a call of it may do anything. */
  private def left(code: Normalized[?]): String =
    val each = code.refused.map((what, why) => s"    - $what: $why")
    (s"(** Functions: ${code.functions.size}. Not normalised: ${code.refused.size}." :: each)
      .mkString("\n") + " *)"

  /** A function: its parameters and the statement of its body. */
  private def function(f: AnfFunction[List[String]], printer: RocqAnf): String =
    val params = f.params.map(RocqAnf.text).mkString("[", "; ", "]")
    val body = printer.enclosed(f.body).map("    " + _)
    (s"Definition ${f.name} : func :=" :: s"  Func $params" :: body).mkString("\n") + "."

  /** Which function answers a call: by the definition's name, or the class's. */
  private def table(functions: List[AnfFunction[?]]): String =
    def by(kind: PartialFunction[FunctionKind, String], over: String): List[String] =
      val chosen = functions.flatMap(f => kind.lift(f.kind).map(test => s"    if $test then Some ${f.name} else"))
      (s"  (fun $over =>" :: chosen) :+ "    None)"
    val named = (s: Sym) => s"sym_eqb s ${RocqAnf.sym(s)}"
    val methods = by({ case FunctionKind.Method(s) => named(s) }, "s")
    val inits = by({ case FunctionKind.Init(c) => s"String.eqb cls \"$c\"" }, "cls")
    val lazies = by({ case FunctionKind.Lazy(s) => named(s) }, "s")
    val lambdas = by({ case FunctionKind.Lambda(s) => named(s) }, "s")
    val thunks = by({ case FunctionKind.Thunk(s) => named(s) }, "s")
    ("Definition Code_functions : functions := Functions" :: methods ::: inits ::: lazies ::: lambdas ::: thunks)
      .mkString("\n") + "."

  /** The definitions from outside the code calls, and that the library says the same of their arguments. */
  private def outside(calls: List[(Sym, List[Boolean])]): String =
    val each = calls.map((s, byName) => s"(${RocqAnf.sym(s)}, ${byName.mkString("[", "; ", "]")})")
    s"""(** The definitions from outside the code calls, each with the arguments it is given as thunks: the
       |    library takes the same by name. *)
       |Definition Code_outside : list (sym * list bool) :=
       |  ${each.mkString("[", ";\n   ", "]")}.
       |
       |Lemma Code_outside_agrees : forallb (fun taken => Prims.takes (fst taken) (snd taken)) Code_outside = true.
       |Proof. vm_compute. reflexivity. Qed.""".stripMargin
