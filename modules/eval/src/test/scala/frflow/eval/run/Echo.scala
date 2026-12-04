package frflow.eval.run

import frflow.core.code.{Attachment, Code, CodeTable}
import frflow.core.expr.{Binder, Value}
import frflow.core.name.*
import frflow.core.{Sited, Theory}
import frflow.core.spec.{Node, Reliance, Statement, Written}
import frflow.core.term.Bound
import frflow.core.term.language.Sym
import frflow.core.ty.Ty
import frflow.core.vocab.{Define, DefineForm, Symbol, SymbolType, ValueKind, Vocabulary}

/** A theory of one claim, for the evaluator's tests: `echo` returns its input, written as a claim:
  * `forall((x: Term[String]) => echo(x) === x)`, its post over the input `x`.
  */
object Echo:
  val op: SymbolName = SymbolName("echo")
  val claim: NodeId = NodeId("EchoReturnsInput")
  private val here = RelPath.fromIdentifiers("src", "Echo.scala")
  private val echo =
    Symbol(op, "the input, returned", SymbolType.Typed(Ty.FnOf(List(Ty.Str), Ty.Str)), ValueKind.Definition)

  private val formula = Written.formula([T[_]] => (s: Sym[T]) => s.forall(Bound[String]("x", Ty.Str))(x =>
    s.eq[String](s.app(s.param[String => String](op, Ty.FnOf(List(Ty.Str), Ty.Str)), x), x)),
    SourceText("forall((x: Term[String]) => echo(x) === x)"))

  /** `echo("hi") === "hi"`, an example's fact. */
  val example: Written[frflow.core.expr.Expr] = Written.formula([T[_]] => (s: Sym[T]) =>
    s.eq[String](s.app(s.param[String => String](op, Ty.FnOf(List(Ty.Str), Ty.Str)), hi(s)), hi(s)),
    SourceText("echo(\"hi\") is \"hi\""))
  private def hi[T[_]](s: Sym[T]): T[String] = s.lit("hi", Value.Str("hi"), Ty.Str)

  private val x = Binder(VarId.level(0), "x", Ty.Str)
  /** `x => x`: the define that meets the claim. */
  val same: Define = Define(DefName("same"),
    Written.lambda(List(x), [T[_]] => (s: Sym[T]) => s.free[String](x), SourceText("x => x")), DefineForm.Function)
  /** `x => "wrong"`: a define that does not. */
  val wrong: Define = Define(DefName("wrong"), Written.lambda(List(x), [T[_]] => (s: Sym[T]) =>
    s.lit("wrong", Value.Str("wrong"), Ty.Str), SourceText("x => \"wrong\"")), DefineForm.Function)

  /** The theory, with `code` as `echo`'s proven define. */
  def theory(code: Define): Theory =
    val node = Node(claim, "Echo returns its input.", Statement.Claim(formula, Reliance.Relied))
    Theory(KbName("Echo"), Vocabulary(Nil, Nil, List(echo), List(code)), List(Sited(node, Span(here, 0))), Nil,
      CodeTable(Map(op -> Attachment(Code.Proven(code.name), here))))
