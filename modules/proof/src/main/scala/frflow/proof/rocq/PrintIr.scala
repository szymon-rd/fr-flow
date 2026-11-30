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

  def atom(v: V): String = v match
    case V.Var(x)            => s"(AVar ${text(x)})"
    case V.Const(c)          => s"(AVal ${constant(c)})"
    case V.Unit              => "(AVal VUnit)"
    case V.Module(n)         => s"(AVal (VObj (Module ${text(n)})))"
    case V.Many(vs)          => s"(AMany ${listed(vs.map(atom))})"
    case V.Function(stub, k) => s"(AFn ${stubs(stub)} ${kept(k)})"
    case V.ByName(unit, k)   => s"(AByName ${sym(unit)} ${kept(k)})"
    case V.Found(_, key)     => s"(AFound ${text(key)})"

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

  private val named: Map[String, String] = Map("out" -> "POut", "own" -> "POwn", "eq_" -> "PEq", "ne_" -> "PNe",
    "same_" -> "PSame", "is_instance" -> "PIsInstance", "as_instance" -> "PAsInstance", "isa" -> "PIsa",
    "held" -> "PHeld", "get_field" -> "PGetField", "set_field" -> "PSetField", "call_method" -> "PCallMethod",
    "module_obj" -> "PModuleObj", "new_var" -> "PNewVar", "set_var" -> "PSetVar", "apply_" -> "PApply",
    "construct_" -> "PConstruct", "init_" -> "PInit", "return_" -> "PReturn", "no_case" -> "PNoCase")

  /** An operation: the ones on a variable the unit was given name the variable alone, and `rethrow` the name
    * of what was thrown.
    */
  private def prim(name: String, args: List[Arg]): String = (name, args) match
    case ("sought", List(_, key))               => s"PSought ${given_(key)}"
    case ("assign_sought", List(_, key, v))     => s"PAssignSought ${given_(key)} ${given_(v)}"
    case ("call_sought", List(_, key, vs))      => s"PCallSought ${given_(key)} ${given_(vs)}"
    case ("function_sought", List(_, key))      => s"PFunctionSought ${given_(key)}"
    case ("rethrow", List(Arg.Val(V.Var(x))))   => s"PRethrow ${text(x)}"
    case _                                      =>
      val constructor = named.getOrElse(name, throw IllegalArgumentException(s"FrFlow bug: no operation $name"))
      (constructor :: args.map(given_)).mkString(" ")

  private def in(lines: List[String]): List[String] = lines.map("  " + _)

  /** `lines` in parentheses. */
  private def enclosed(lines: List[String]): List[String] = lines match
    case one :: Nil => List(s"($one)")
    case several    => ("(" + several.head) :: several.tail.init.map(" " + _) ::: List(" " + several.last + ")")

  /** A constructor applied to what is on its line, then to statements, each on lines of its own. */
  private def applied(head: String, parts: List[List[String]]): List[String] =
    head :: parts.flatMap(p => in(enclosed(p)))

  /** A statement that goes on with another: the other at the same depth, so a long sequence stays flat. */
  private def then_(head: List[String], next: P): List[String] = head ::: enclosed(apply(next))

  def apply(p: P): List[String] = p match
    case P.Give(v)                    => List(s"Give ${atom(v)}")
    case P.Bind(x, of, next)          => then_(applied(s"Bind ${text(x)}", List(apply(of))), next)
    case P.Let(x, v, next)            => then_(List(s"Let ${text(x)} ${atom(v)}"), next)
    case P.Op("while_", List(Arg.Prog(c), Arg.Prog(body))) => applied("While", List(apply(c), apply(body)))
    case P.Op("out_lazy", List(s, on, targs, Arg.Lazily(each))) =>
      s"OutLazy ${given_(s)} ${given_(on)} ${given_(targs)}" :: in(lazily(each))
    case P.Op(name, args)             => List(s"Do (${prim(name, args)})")
    case P.Truth(v, yes, no)          => applied(s"Truth ${atom(v)}", List(apply(yes), apply(no)))
    case P.Parts(P.Op("unapplied", List(n, v)), names, found, missed) =>
      applied(s"Unapply ${given_(n)} ${given_(v)} ${listed(names.map(text))}", List(apply(found), apply(missed)))
    case P.Parts(other, _, _, _)      => throw IllegalArgumentException(s"FrFlow bug: parts of $other")
    case P.Share(x, shared, next)     => then_(applied(s"Share ${text(x)}", List(apply(shared))), next)
    case P.Use(x)                     => List(s"Use ${text(x)}")
    case P.Stuck(why)                 => List(s"Stuck ${text(why)}")
    case P.Given(names, body)         => applied(s"Given ${listed(names.map(text))}", List(apply(body)))
    case P.Handle(body, handler, last) => "Handle" :: in(enclosed(apply(body))) ::: in(handled(handler)) :::
      in(last.fold(List("None"))(l => enclosed("Some" :: in(enclosed(apply(l))))))

  private def handled(handler: Option[Handler]): List[String] = handler.fold(List("None"))(h =>
    enclosed(s"Some (${text(h.thrown)}, ${text(h.value)}," :: in(apply(h.body)) ::: List(")")))

  /** The arguments of a call that takes some unevaluated: each kept for later, or a statement run now. */
  private def lazily(each: List[Either[V, P]]): List[String] = each match
    case Nil => List("[]")
    case _   =>
      val items = each.map {
        case Left(v)  => List(s"inl ${atom(v)}")
        case Right(q) => "inr" :: in(enclosed(apply(q)))
      }
      val separated = items.zipWithIndex.map((item, i) =>
        if i < items.size - 1 then item.init :+ (item.last + ";") else item)
      ("[" :: in(separated.flatten)) :+ "]"
