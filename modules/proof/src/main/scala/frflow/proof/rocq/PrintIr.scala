package frflow.proof.rocq

import frflow.core.code.Datum
import frflow.core.code.Datum.{Of, Text, Truth, Whole}
import frflow.core.staged.{Arg, Handler, Kept, P, Sym, V}

/** Code as the data `FrFlow/Code/Ir.v` declares: a statement, its atoms and its operations. A function's
  * definition, its unit's name in the place of its body, is written once, under a name (`stubs`), and named where
  * a value holds it.
  */
final class PrintIr(stubs: Map[Datum, String]):
  private def text(s: String): String = "\"" + s.replace("\"", "\"\"") + "\""
  private def listed(items: List[String]): String = items.mkString("[", "; ", "]")

  def sym(s: Sym): String = s match
    case Sym.Member(o, n, sig) => s"(Member ${text(o)} ${text(n)} ${text(sig)})"
    case Sym.Local(n, id)      => s"(Local ${text(n)} $id)"
    case Sym.NoSym             => "NoSym"

  /** A constant as the value the code writes (`Value.of_const`). */
  private def constant(c: Datum): String = c match
    case Of("CNull", _)                                            => "vnull"
    case Of("CBool", List(Truth(b)))                               => s"(VBool $b)"
    case Of("CByte" | "CShort" | "CChar" | "CInt", List(Whole(z))) => s"(vint ($z)%Z)"
    case Of("CLong", List(Whole(z)))                               => s"(vlong ($z)%Z)"
    case Of("CString", List(Text(s)))                              => s"(vstr ${text(s)})"
    case Of("CClassOf", List(Text(n)))                             => s"(VObj (ClassOf ${text(n)}))"
    case other                                                     =>
      throw IllegalArgumentException(s"FrFlow bug: no value of $other")

  /** The variables kept, then whether those the unit was given are kept too. */
  private def kept(k: Kept): String =
    s"${listed(k.entries.map((key, v) => s"(${text(key)}, ${atom(v)})"))} ${k.rest.isDefined}"

  def names(xs: List[String]): String = listed(xs.map(text))

  def atom(v: V): String = v match
    case V.Var(x)           => s"(AVar ${text(x)})"
    case V.Const(c)         => s"(AVal ${constant(c)})"
    case V.Unit             => "(AVal VUnit)"
    case V.Module(n)        => s"(AVal (VObj (Module ${text(n)})))"
    case V.ListOf(vs)       => s"(AList ${listed(vs.map(atom))})"
    case V.Closure(stub, k) => s"(AClosure ${stubs(stub)} ${kept(k)})"
    case V.Thunk(unit, k)   => s"(AThunk ${sym(unit)} ${kept(k)})"
    case V.Captured(_, key) => s"(ACaptured ${text(key)})"

  private def ty(t: Datum): String = PrintData(t, 0).linesIterator.map(_.trim).mkString(" ")

  /** What an operation is given, on its line. */
  private def given_(a: Arg): String = a match
    case Arg.Val(v)    => atom(v)
    case Arg.Vals(vs)  => listed(vs.map(atom))
    case Arg.Text(s)   => text(s)
    case Arg.Name(s)   => sym(s)
    case Arg.Type(t)   => ty(t)
    case Arg.Types(ts) => listed(ts.map(ty))
    case Arg.Count(n)  => n.toString
    case Arg.Scope(k)  => kept(k)
    case other         => throw IllegalArgumentException(s"FrFlow bug: no argument on a line in $other")

  private val named: Map[String, String] = Map("call_extern" -> "PCallExtern", "call_override" -> "PCallOverride",
    "eq_" -> "PEq", "ne_" -> "PNe", "ref_eq" -> "PRefEq", "instance_of" -> "PInstanceOf", "cast" -> "PCast",
    "get_var" -> "PGetVar", "get_field" -> "PGetField", "set_field" -> "PSetField", "call_method" -> "PCallMethod",
    "module_obj" -> "PModule", "new_var" -> "PNewVar", "set_var" -> "PSetVar", "apply_" -> "PApply",
    "new_" -> "PNew", "init_" -> "PInit", "return_from" -> "PReturnFrom", "match_error" -> "PMatchError")

  /** An operation; `rethrow` is given the name of what was thrown. */
  private def prim(name: String, args: List[Arg]): String = (name, args) match
    case ("rethrow", List(Arg.Val(V.Var(x)))) => s"PRethrow ${text(x)}"
    case _                                    =>
      val constructor = named.getOrElse(name, throw IllegalArgumentException(s"FrFlow bug: no operation $name"))
      (constructor :: args.map(given_)).mkString(" ")

  private def in(lines: List[String]): List[String] = lines.map("  " + _)

  /** `lines` in parentheses. */
  def enclosed(lines: List[String]): List[String] = lines match
    case one :: Nil => List(s"($one)")
    case several    => ("(" + several.head) :: several.tail.init.map(" " + _) ::: List(" " + several.last + ")")

  /** A constructor applied to what is on its line, then to statements, each on lines of its own. */
  private def applied(head: String, parts: List[List[String]]): List[String] =
    head :: parts.flatMap(p => in(enclosed(p)))

  /** A statement that goes on with another: the other at the same depth, so a long sequence stays flat. */
  private def then_(head: List[String], next: P): List[String] = head ::: enclosed(apply(next))

  def apply(p: P): List[String] = p match
    case P.Return(v)           => List(s"Return ${atom(v)}")
    case P.Bind(x, of, next)   => then_(applied(s"Bind ${text(x)}", List(apply(of))), next)
    case P.Op("while_", List(Arg.Prog(c), Arg.Prog(body))) => applied("While", List(apply(c), apply(body)))
    case P.Op(name, args)      => List(s"Op (${prim(name, args)})")
    case P.If(v, yes, no)      => applied(s"If ${atom(v)}", List(apply(yes), apply(no)))
    case P.Unapply(P.Op("unapplied", List(n, v)), names, found, missed) =>
      applied(s"Unapply ${given_(n)} ${given_(v)} ${listed(names.map(text))}", List(apply(found), apply(missed)))
    case P.Unapply(other, _, _, _) => throw IllegalArgumentException(s"FrFlow bug: parts of $other")
    case P.Join(x, shared, next)   => then_(applied(s"Join ${text(x)}", List(apply(shared))), next)
    case P.Jump(x)             => List(s"Jump ${text(x)}")
    case P.Abort(why)          => List(s"Abort ${text(why)}")
    case P.Try(body, handler, finalizer) => "Try" :: in(enclosed(apply(body))) ::: in(handled(handler)) :::
      in(finalizer.fold(List("None"))(l => enclosed("Some" :: in(enclosed(apply(l))))))

  private def handled(handler: Option[Handler]): List[String] = handler.fold(List("None"))(h =>
    enclosed(s"Some (${text(h.thrown)}, ${text(h.value)}," :: in(apply(h.body)) ::: List(")")))
