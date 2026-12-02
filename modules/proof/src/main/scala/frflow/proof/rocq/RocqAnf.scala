package frflow.proof.rocq

import frflow.core.anf.{Anf, Captures, Handler, Sym}
import frflow.core.code.Datum
import frflow.core.code.Datum.{Of, Text, Truth, Whole}

/** Code as the data `FrFlow/Code/Anf.v` declares, as an interpreter of A-normal form: an atom is its text, a
  * statement its lines. A closure's definition is written once, under a name (`stubs`: those of the closures a
  * statement holds, `Closures`), and named where a value holds it. A closure the code makes and uses nowhere
  * (a local function never called) is in no statement: it has no name, and its text is printed nowhere.
  */
final class RocqAnf(stubs: Map[Datum, String]) extends Anf[String, List[String]]:
  private type S = List[String]
  private def listed(items: List[String]): String = items.mkString("[", "; ", "]")
  private def in(lines: S): S = lines.map("  " + _)

  /** `lines` in parentheses. */
  def enclosed(lines: S): S = lines match
    case one :: Nil => List(s"($one)")
    case several    => ("(" + several.head) :: several.tail.init.map(" " + _) ::: List(" " + several.last + ")")

  /** A constructor applied to what is on its line, then to statements, each on lines of its own. */
  private def applied(head: String, parts: List[S]): S = head :: parts.flatMap(p => in(enclosed(p)))

  /** A statement that goes on with another: the other at the same depth, so a long sequence stays flat. */
  private def then_(head: S, next: S): S = head ::: enclosed(next)

  private def op(constructor: String, args: String*): S = List(s"Op (${(constructor +: args).mkString(" ")})")
  private def captures(c: Captures[String]): String =
    s"${listed(c.entries.map((key, a) => s"(${RocqAnf.text(key)}, $a)"))} ${c.inherited}"
  private def ty(t: Datum): String = PrintData(t, 0).linesIterator.map(_.trim).mkString(" ")
  private def text(s: String): String = RocqAnf.text(s)
  private def sym(s: Sym): String = RocqAnf.sym(s)

  def variable(name: String): String = s"(AVar ${text(name)})"
  def unit: String = "(AVal VUnit)"
  def const(c: Datum): String = s"(AVal ${RocqAnf.constant(c)})"
  def module(name: String): String = s"(AVal (VObj (Module ${text(name)})))"
  def list(elems: List[String]): String = s"(AList ${listed(elems)})"
  def closure(stub: Datum, c: Captures[String]): String =
    s"(AClosure ${stubs.getOrElse(stub, RocqAnf.inNoStatement)} ${captures(c)})"
  def thunk(function: Sym, c: Captures[String]): String = s"(AThunk ${sym(function)} ${captures(c)})"
  def captured(key: String): String = s"(ACaptured ${text(key)})"

  def ret(a: String): S = List(s"Return $a")
  def bind(name: String, of: S, next: S): S = then_(applied(s"Bind ${text(name)}", List(of)), next)
  def iff(test: String, yes: S, no: S): S = applied(s"If $test", List(yes, no))
  def loop(test: S, body: S): S = applied("While", List(test, body))
  def join(name: String, shared: S, next: S): S = then_(applied(s"Join ${text(name)}", List(shared)), next)
  def jump(name: String): S = List(s"Jump ${text(name)}")
  def abort(why: String): S = List(s"Abort ${text(why)}")
  def unapply(extracted: String, names: List[String], found: S, missed: S): S =
    applied(s"Unapply ${names.size} $extracted ${listed(names.map(text))}", List(found, missed))
  def tryy(body: S, handler: Option[Handler[S]], finalizer: Option[S]): S =
    val handled = handler.fold(List("None"))(h =>
      enclosed(s"Some (${text(h.thrown)}, ${text(h.value)}," :: in(h.body) ::: List(")")))
    val last = finalizer.fold(List("None"))(l => enclosed("Some" :: in(enclosed(l))))
    "Try" :: in(enclosed(body)) ::: in(handled) ::: in(last)

  def callMethod(s: Sym, on: String, args: List[String]): S = op("PCallMethod", sym(s), on, listed(args))
  def callExtern(s: Sym, on: String, targs: List[Datum], args: List[String]): S =
    op("PCallExtern", sym(s), on, listed(targs.map(ty)), listed(args))
  def callOverride(s: Sym, on: String, targs: List[Datum], args: List[String]): S =
    op("PCallOverride", sym(s), on, listed(targs.map(ty)), listed(args))
  def applyClosure(f: String, args: List[String]): S = op("PApply", f, listed(args))
  def create(cls: String, c: Captures[String], args: List[String]): S =
    op("PNew", text(cls), captures(c), listed(args))
  def init(cls: String, on: String, args: List[String]): S = op("PInit", text(cls), on, listed(args))

  def getField(on: String, name: String): S = op("PGetField", on, text(name))
  def setField(on: String, name: String, value: String): S = op("PSetField", on, text(name), value)
  def moduleObject(cls: String): S = op("PModule", text(cls))
  def newVar(cls: String, value: String): S = op("PNewVar", text(cls), value)
  def getVar(variable: String): S = op("PGetVar", variable)
  def setVar(variable: String, value: String): S = op("PSetVar", variable, value)

  def equal(a: String, b: String): S = op("PEq", a, b)
  def notEqual(a: String, b: String): S = op("PNe", a, b)
  def sameReference(a: String, b: String): S = op("PRefEq", a, b)
  def instanceOf(a: String, t: Datum): S = op("PInstanceOf", a, ty(t))
  def cast(a: String, t: Datum): S = op("PCast", a, ty(t))
  def returnFrom(a: String, method: String): S = op("PReturnFrom", a, text(method))
  def rethrow(thrown: String): S = op("PRethrow", text(thrown))
  def matchError: S = op("PMatchError")

object RocqAnf:
  /** In place of the name of a closure no statement holds: no definition of Rocq's, so never read by it. */
  val inNoStatement: String = "stub_in_no_statement"

  def text(s: String): String = "\"" + s.replace("\"", "\"\"") + "\""

  def sym(s: Sym): String = s match
    case Sym.Member(o, n, sig) => s"(Member ${text(o)} ${text(n)} ${text(sig)})"
    case Sym.Local(n, id)      => s"(Local ${text(n)} $id)"
    case Sym.NoSym             => "NoSym"

  /** A constant as the value the code writes (`Value.of_const`). */
  def constant(c: Datum): String = c match
    case Of("CNull", _)                                            => "vnull"
    case Of("CBool", List(Truth(b)))                               => s"(VBool $b)"
    case Of("CByte" | "CShort" | "CChar" | "CInt", List(Whole(z))) => s"(vint ($z)%Z)"
    case Of("CLong", List(Whole(z)))                               => s"(vlong ($z)%Z)"
    case Of("CString", List(Text(s)))                              => s"(vstr ${text(s)})"
    case Of("CClassOf", List(Text(n)))                             => s"(VObj (ClassOf ${text(n)}))"
    case other                                                     =>
      throw IllegalArgumentException(s"FrFlow bug: no value of $other")
