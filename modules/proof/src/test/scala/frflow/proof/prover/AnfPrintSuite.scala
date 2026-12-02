package frflow.proof.prover

import frflow.core.anf.{Anf, AnfFunction, Captures, Code, FunctionKind, Handler, Normalized, OutsideCalls, Sym}
import frflow.core.code.Datum
import frflow.proof.rocq.AnfModule

/** Code in A-normal form as the Rocq file of data it is printed to (`FrFlow/Code/Anf.v`), and what the other
  * interpreters make of the same code.
  */
class AnfPrintSuite extends munit.FunSuite:
  private val check = Sym.Member("a.Herd", "check", ":scala.Unit")
  private val made = Sym.Local("a.Herd $anonfun", 3)
  private val stub = Datum.Of("DefDef", List(Datum.Text("stub")))
  private val interrupt = Sym.Member("java.lang.Thread", "interrupt", ":scala.Unit")
  private val getOrElse = Sym.Member("scala.Option", "getOrElse", "1,scala.Function0:java.lang.Object")
  private val fallback = Sym.Local("<by-name>", 4)

  /** `if owner ne current then abort else current.interrupt()`, on what the method is given. */
  private def checking[A, S](alg: Anf[A, S]): S =
    import alg.*
    bind("held_2", getField(variable("this"), "owner"),
      bind("test_3", notEqual(variable("current_1"), variable("held_2")),
        iff(variable("test_3"), abort("another thread"), callExtern(interrupt, variable("current_1"), Nil, Nil))))

  /** A closure made, capturing a variable; a `try` with a handler and a finalizer; a call given a thunk. */
  private def making[A, S](alg: Anf[A, S]): S =
    import alg.*
    val closure_ = closure(stub, Captures(List("x#1" -> variable("x_1")), inherited = true))
    val given_ = thunk(fallback, Captures(Nil, inherited = true))
    bind("f_1", ret(closure_),
      tryy(applyClosure(variable("f_1"), Nil), Some(Handler("thrown_2", "e_3", rethrow("thrown_2"))),
        Some(callExtern(getOrElse, variable("f_1"), Nil, List(given_)))))

  private val code: Code = [A, S] => (alg: Anf[A, S]) => Normalized(List(
    AnfFunction(FunctionKind.Method(check), "m_Herd_check_1", List("current_1"), checking(alg)),
    AnfFunction(FunctionKind.Init("a.Herd"), "init_Herd_new_2", Nil, alg.ret(alg.unit)),
    AnfFunction(FunctionKind.Lambda(made), "fn_anonfun_3", Nil, making(alg)),
    AnfFunction(FunctionKind.Thunk(fallback), "by_name_4", Nil, alg.getVar(alg.captured("x#1")))),
    List("a.Herd.later" -> "a lazy value made in a method"))

  private val printed = AnfModule(code)

  private def has(part: String): Unit = assert(printed.contains(part), s"not in the file:\n$part\n\n$printed")

  test("the file says how many functions it holds, and what was not normalised, with the reason") {
    has("(** Functions: 4. Not normalised: 1.\n" +
      "    - a.Herd.later: a lazy value made in a method *)")
  }

  test("a function is its parameters and a statement: data, with no variable of the prover in it") {
    has("Definition m_Herd_check_1 : func :=\n  Func [\"current_1\"]")
    has("Definition init_Herd_new_2 : func :=\n  Func []\n    (Return (AVal VUnit)).")
    has("Definition by_name_4 : func :=\n  Func []\n    (Op (PGetVar (ACaptured \"x#1\"))).")
  }

  test("an operation names what it is on by atoms: locals by their names") {
    has("(Op (PGetField (AVar \"this\") \"owner\"))")
    has("(Op (PNe (AVar \"current_1\") (AVar \"held_2\")))")
    has("(If (AVar \"test_3\")")
    has("(Abort \"another thread\")")
  }

  test("a closure holds its definition, written once, and the variables it captures") {
    has("Definition stub_1 : tree :=")
    has("(Return (AClosure stub_1 [(\"x#1\", (AVar \"x_1\"))] true))")
  }

  test("a closure the code makes and uses nowhere is in no statement: the file has no definition for it") {
    val unused = Datum.Of("DefDef", List(Datum.Text("unused")))
    val dropped: Code = [A, S] => (alg: Anf[A, S]) =>
      val _ = alg.closure(unused, Captures(Nil, inherited = true))
      Normalized(List(AnfFunction(FunctionKind.Init("a.Herd"), "init_Herd_new_1", Nil, alg.ret(alg.unit))), Nil)
    assert(!AnfModule(dropped).contains("stub"), AnfModule(dropped))
  }

  test("a try is given its body, what handles what is thrown by the names it binds, and its finalizer") {
    has("(Op (PApply (AVar \"f_1\") []))")
    has("(Some (\"thrown_2\", \"e_3\",")
    has("Op (PRethrow \"thrown_2\")")
  }

  test("the calls outside the code are found by an interpreter of their own: each with what it is given by name") {
    assertEquals(OutsideCalls.of(code), List(interrupt -> Nil, getOrElse -> List(true)))
    has("""Definition Code_outside : list (sym * list bool) :=
          |  [((Member "java.lang.Thread" "interrupt" ":scala.Unit"), []);
          |   ((Member "scala.Option" "getOrElse" "1,scala.Function0:java.lang.Object"), [true])].""".stripMargin)
    has("Lemma Code_outside_agrees : forallb (fun taken => Prims.takes (fst taken) (snd taken)) Code_outside = true.")
  }

  test("the functions are found by what is called: a definition's name, or a class's") {
    has("Definition Code_functions : functions := Functions")
    has("    if sym_eqb s (Member \"a.Herd\" \"check\" \":scala.Unit\") then Some m_Herd_check_1 else")
    has("    if String.eqb cls \"a.Herd\" then Some init_Herd_new_2 else")
    has("    if sym_eqb s (Local \"a.Herd $anonfun\" 3) then Some fn_anonfun_3 else")
    has("    if sym_eqb s (Local \"<by-name>\" 4) then Some by_name_4 else")
  }
