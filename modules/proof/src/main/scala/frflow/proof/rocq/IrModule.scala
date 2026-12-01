package frflow.proof.rocq

import frflow.core.code.Datum
import frflow.core.staged.{Arg, Handler, Kept, P, StagedCode, StagedUnit, UnitKind, V}

/** Staged code as one Rocq file of data (`FrFlow/Code/Ir.v`): the definitions function values hold in place of
  * their trees, each unit's statement, `Code_units`, which gives a unit by what is called, and what the staging
  * took of the definitions from outside, with the proof that the library says the same.
  */
object IrModule:
  private val header =
    """From Stdlib Require Import String List ZArith.
      |Require Import FrFlow.Jvm.Machine.
      |Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
      |Require Import FrFlow.Code.Ir.
      |Require FrFlow.Code.Prims.
      |Import ListNotations.
      |Open Scope string_scope.""".stripMargin

  def apply(code: StagedCode): String =
    val stubs = code.units.flatMap(u => held(u.body)).distinct.zipWithIndex.map((d, i) => d -> s"stub_${i + 1}").toMap
    val printer = PrintIr(stubs)
    val held_ = stubs.toList.sortBy(_._2.drop(5).toInt).map(stub).mkString("\n\n")
    List(left(code), header, held_, code.units.map(unit(_, printer)).mkString("\n\n"), table(code.units, printer),
      outside(code, printer)).filter(_.nonEmpty).mkString("\n\n") + "\n"

  /** What was not read into a statement, and why: a call of it may do anything. */
  private def left(code: StagedCode): String =
    val each = code.unstaged.map((what, why) => s"    - $what: $why")
    (s"(** Statements: ${code.units.size} units. Not read into a statement: ${code.unstaged.size}." :: each)
      .mkString("\n") + " *)"

  private def stub(d: Datum, name: String): String = s"Definition $name : tree :=\n${PrintData(d, 2)}."

  /** A unit's statement. A method and an initialiser are begun with the variables their object keeps
    * (`Ir.on_object`), which the staging names first: that is no statement of the unit.
    */
  private def unit(u: StagedUnit, printer: PrintIr): String =
    val body = u.body match
      case P.Bind("sc", P.Op("captured", _), rest) => rest
      case other                                   => other
    (s"Definition ${u.name} : stmt :=" :: printer(body).map("  " + _)).mkString("\n") + "."

  /** Which unit answers a call: by the definition's name, or the class's. */
  private def table(units: List[StagedUnit], printer: PrintIr): String =
    def by(kind: PartialFunction[UnitKind, String], over: String): List[String] =
      val chosen = units.flatMap(u => kind.lift(u.kind).map(test => s"    if $test then Some ${u.name} else"))
      (s"  (fun $over =>" :: chosen) :+ "    None)"
    val methods = by({ case UnitKind.Method(s) => s"sym_eqb s ${printer.sym(s)}" }, "s")
    val inits = by({ case UnitKind.Init(c) => s"String.eqb cls \"$c\"" }, "cls")
    val lazies = by({ case UnitKind.Lazy(s) => s"sym_eqb s ${printer.sym(s)}" }, "s")
    val functions = by({ case UnitKind.Function(s) => s"sym_eqb s ${printer.sym(s)}" }, "s")
    val byName = by({ case UnitKind.ByName(s) => s"sym_eqb s ${printer.sym(s)}" }, "s")
    ("Definition Code_units : units := Units" :: methods ::: inits ::: lazies ::: functions ::: byName)
      .mkString("\n") + "."

  /** What the staging took of the definitions from outside, and that the library says the same. */
  private def outside(code: StagedCode, printer: PrintIr): String =
    val each = code.outside.map((s, taken) => s"(${printer.sym(s)}, ${taken.mkString("[", "; ", "]")})")
    s"""(** The definitions from outside the code calls, each with the arguments the staging took it to take
       |    unevaluated: the library says the same of each. *)
       |Definition Code_outside : list (sym * list bool) :=
       |  ${each.mkString("[", ";\n   ", "]")}.
       |
       |Lemma Code_outside_agrees : forallb (fun taken => Prims.takes (fst taken) (snd taken)) Code_outside = true.
       |Proof. vm_compute. reflexivity. Qed.""".stripMargin

  /** The definitions the function values of a statement hold. */
  private def held(p: P): List[Datum] = p match
    case P.Give(v)                 => inValue(v)
    case P.Bind(_, of, next)       => held(of) ++ held(next)
    case P.Let(_, v, next)         => inValue(v) ++ held(next)
    case P.Op(_, args)             => args.flatMap(inArg)
    case P.Truth(v, yes, no)       => inValue(v) ++ held(yes) ++ held(no)
    case P.Parts(of, _, found, no) => held(of) ++ held(found) ++ held(no)
    case P.Share(_, shared, next)  => held(shared) ++ held(next)
    case P.Given(_, body)          => held(body)
    case P.Handle(body, h, last)   => held(body) ++ h.toList.flatMap(inHandler) ++ last.toList.flatMap(held)
    case P.Use(_) | P.Stuck(_)     => Nil

  private def inHandler(h: Handler): List[Datum] = held(h.body)

  private def inKept(k: Kept): List[Datum] = k.entries.flatMap((_, v) => inValue(v))

  private def inValue(v: V): List[Datum] = v match
    case V.Function(stub, kept) => stub :: inKept(kept)
    case V.ByName(_, kept)      => inKept(kept)
    case V.Many(vs)             => vs.flatMap(inValue)
    case _                      => Nil

  private def inArg(a: Arg): List[Datum] = a match
    case Arg.Val(v)       => inValue(v)
    case Arg.Vals(vs)     => vs.flatMap(inValue)
    case Arg.Prog(p)      => held(p)
    case Arg.Scope(k)     => inKept(k)
    case Arg.Lazily(each) => each.flatMap(_.fold(inValue, held))
    case _                => Nil
