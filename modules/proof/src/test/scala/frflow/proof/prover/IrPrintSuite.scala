package frflow.proof.prover

import frflow.core.code.Datum
import frflow.core.staged.{Arg, Handler, Kept, P, StagedCode, StagedUnit, Sym, UnitKind, V}
import frflow.proof.rocq.IrModule

/** Staged code as the Rocq file of data it is printed to (`FrFlow/Code/Ir.v`). */
class IrPrintSuite extends munit.FunSuite:
  private val check = Sym.Member("a.Herd", "check", ":scala.Unit")
  private val made = Sym.Local("a.Herd $anonfun", 3)
  private val stub = Datum.Of("DefDef", List(Datum.Text("stub")))
  private def op(name: String, args: Arg*): P = P.Op(name, args.toList)
  private def value(name: String): Arg = Arg.Val(V.Var(name))

  /** `if owner ne current then abort else ()`, on what the method is given. */
  private val checking: P = P.Bind("sc", op("captured", value("this")), P.Fun(List("current_1"),
    P.Bind("held_2", op("get_field", value("this"), Arg.Text("owner")),
      P.Bind("test_3", op("ne_", value("current_1"), value("held_2")),
        P.If(V.Var("test_3"), P.Abort("another thread"), P.Return(V.Unit))))))

  /** A function made, keeping a variable; and a `try` with a handler and what is run last. */
  private val making: P = P.Let("f_1", V.Closure(stub, Kept(List("x#1" -> V.Var("x_1")), Some("sc"))),
    P.Try(op("apply_", value("f_1"), Arg.Vals(Nil)),
      Some(Handler("thrown_2", "e_3", op("rethrow", value("thrown_2")))), Some(P.Return(V.Unit))))

  private val code = StagedCode(List(
    StagedUnit(UnitKind.Method(check), "m_Herd_check_1", checking),
    StagedUnit(UnitKind.Init("a.Herd"), "init_Herd_new_2", P.Return(V.Unit)),
    StagedUnit(UnitKind.Function(made), "fn_anonfun_3", making),
    StagedUnit(UnitKind.ByName(Sym.Local("<by-name>", 4)), "by_name_4",
      op("get_captured", value("sc"), Arg.Text("x#1")))),
    List("a.Herd.later" -> "a lazy value made in a method"),
    List(Sym.Member("scala.Option", "getOrElse", "1,scala.Function0:java.lang.Object") -> List(true),
      Sym.Member("java.lang.Thread", "interrupt", ":scala.Unit") -> Nil))

  private val printed = IrModule(code)

  private def has(part: String): Unit = assert(printed.contains(part), s"not in the file:\n$part\n\n$printed")

  test("the file says how many units it holds, and what was not read into a statement, with the reason") {
    has("(** Statements: 4 units. Not read into a statement: 1.\n" +
      "    - a.Herd.later: a lazy value made in a method *)")
  }

  test("a unit is a statement: data, with no variable of the prover in it") {
    has("Definition m_Herd_check_1 : stmt :=\n  Fun [\"current_1\"]")
    has("Definition init_Herd_new_2 : stmt :=\n  Return (AVal VUnit).")
    has("Definition by_name_4 : stmt :=\n  Op (PGetCaptured \"x#1\").")
  }

  test("a method's statement begins at its arguments: the variables its object keeps are no statement of it") {
    assert(!printed.contains("captured"), printed)
  }

  test("an operation names what it is on by atoms: locals by their names") {
    has("(Op (PGetField (AVar \"this\") \"owner\"))")
    has("(Op (PNe (AVar \"current_1\") (AVar \"held_2\")))")
    has("(If (AVar \"test_3\")")
    has("(Abort \"another thread\")")
  }

  test("a function value holds its definition, written once, and the variables it keeps") {
    has("Definition stub_1 : tree :=")
    has("Let \"f_1\" (AClosure stub_1 [(\"x#1\", (AVar \"x_1\"))] true)")
  }

  test("a try is given its body, what handles what is thrown by the names it binds, and what is run last") {
    has("(Op (PApply (AVar \"f_1\") []))")
    has("(Some (\"thrown_2\", \"e_3\",")
    has("Op (PRethrow \"thrown_2\")")
  }

  test("what the staging took of each definition from outside is listed, and checked against the library") {
    has("""Definition Code_outside : list (sym * list bool) :=
          |  [((Member "scala.Option" "getOrElse" "1,scala.Function0:java.lang.Object"), [true]);
          |   ((Member "java.lang.Thread" "interrupt" ":scala.Unit"), [])].""".stripMargin)
    has("Lemma Code_outside_agrees : forallb (fun taken => Prims.takes (fst taken) (snd taken)) Code_outside = true.")
  }

  test("the units are found by what is called: a definition's name, or a class's") {
    has("Definition Code_units : units := Units")
    has("    if sym_eqb s (Member \"a.Herd\" \"check\" \":scala.Unit\") then Some m_Herd_check_1 else")
    has("    if String.eqb cls \"a.Herd\" then Some init_Herd_new_2 else")
    has("    if sym_eqb s (Local \"a.Herd $anonfun\" 3) then Some fn_anonfun_3 else")
    has("    if sym_eqb s (Local \"<by-name>\" 4) then Some by_name_4 else")
  }
