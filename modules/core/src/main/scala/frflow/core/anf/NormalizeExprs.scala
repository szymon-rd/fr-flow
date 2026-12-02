package frflow.core.anf

import frflow.core.code.Datum

/** An expression normalised: what its tree says of names and of the order of evaluation is read here; what
  * depends on values is left to the operations.
  */
private[anf] trait NormalizeExprs[A, S] extends NormalizeBase[A, S]:
  import Tree.*

  /** What a call is given: a tree to evaluate, or a value it already is. */
  type Given = Either[A, Tree]

  def applied(f: Tree, targs: List[Datum], args: List[Given])(using Scope): R
  def select(on: R, s: Sym, targs: List[Datum], args: List[Given])(using Scope): R
  def ident(s: Sym, targs: List[Datum], args: List[Given])(using Scope): R
  def function(d: DefDef, group: List[DefDef])(using Scope): A
  def thunk(t: Tree)(using Scope): A
  def construct(ty: Datum, ctor: Sym, targs: List[Datum], args: List[Given])(using Scope): R
  def matched(a: A, cases: List[Tree])(using Scope): R
  def tried(t: Try)(using Scope): R

  def expr(t: Tree)(using e: Scope): R = t match
    case Literal(c)              => constant(c)
    case Ident(s)                => ident(s, Nil, Nil)
    case Select(on, s)           => select(expr(on), s, Nil, Nil)
    case This(cls)               => thisOf(cls)
    case Apply(f, args)          => applied(f, Nil, args.map(Right(_)))
    case TypeApply(f, targs)     => applied(f, targs, Nil)
    case Typed(x, _)             => expr(x)
    case Block(stats, result)    => block(stats)(inner => expr(result)(using inner))
    case Inlined(bindings, body) => block(bindings)(inner => expr(body)(using inner))
    case If(c, a, b)             => bind(expr(c), "test")(v => does(alg.iff(v, stmt(expr(a)), stmt(expr(b)))))
    case While(c, body)          => does(alg.loop(stmt(expr(c)), stmt(expr(body))))
    case Assign(to, rhs)         => assigned(to, rhs)
    case Match(on, cases)        => bind(expr(on), "matched")(v => matched(v, cases))
    case t: Try                  => tried(t)
    case Return(x, from)         => bind(expr(x), "returned")(v => does(alg.returnFrom(v, from.key)))
    case Closure(Ident(s))       => closure(s.key)
    case Repeated(elems)         => each(elems.map(expr), "elem")(vs => value(alg.list(vs)))
    case other                   => abort(unmeant(other))

  private def unmeant(t: Tree): String = t match
    case New(_)                 => "a class made with no constructor called"
    case Closure(_)             => "a function value of what is no function made here"
    case Unmeant("Super")       => "a member of a parent, called past this class's own"
    case Unmeant("SelectOuter") => "a member of an enclosing object, reached from inside"
    case Unmeant("SummonFrom")  => "a choice made by the compiler where the code is inlined"
    case _                      => "a tree that is no expression"

  private def constant(c: Datum): R = c match
    case Datum.Of("CFloat" | "CDouble", _) => abort("a floating-point constant")
    case Datum.Of("CUnit", _)              => value(alg.unit)
    case _                                 => value(alg.const(c))

  /** `this` of the class `cls`. */
  def thisOf(cls: String)(using Scope): R = table.classOf(cls) match
    case Some(c) if table.isModule(c) => does(alg.moduleObject(cls))
    case Some(_)                      =>
      lookup(s"this:$cls").getOrElse(abort(s"this, of a class the code is not in: $cls"))
    case None                         => abort(s"this, of a class that is not the program's: $cls")

  private def closure(key: String)(using e: Scope): R = e.bound.get(key) match
    case Some(Bound.Made(a, _, _)) => value(a)
    case Some(_)                   => abort(s"a function value that is not in scope: $key")
    case None                      =>
      if e.capturing then value(alg.captured(key)) else abort(s"a function value that is not in scope: $key")

  /** The statements of a block in order, then what follows them in the scope they leave. */
  def block(stats: List[Tree])(next: Scope => R)(using e: Scope): R = stats match
    case Nil        => next(e)
    case st :: rest => st match
      case v @ ValDef(s, flags, _, Some(rhs)) =>
        if flags.contains("Lazy") then refuse("a lazy value made in a method")
        local(v, rhs)(block(rest)(next)(using _))
      case ValDef(s, _, _, None)          => abort(s"a value with no right side: ${s.key}")
      case d: DefDef                      =>
        val x = e.names.fresh(d.s.key.takeWhile(_ != '#'))
        val made = function(d, (st :: rest).collect { case g: DefDef => g })
        val inner = e.having(d.s.key, Bound.Made(alg.variable(x), d))
        does(alg.bind(x, alg.ret(made), stmt(block(rest)(next)(using inner))))
      case _: ClassDef | Unmeant("TypeDef" | "Imported" | "Exported") => block(rest)(next)
      case other                          => after(expr(other))(block(rest)(next))

  /** A `val` or a `var` of a method: a `var` is held by an object made for it. */
  private def local(d: ValDef, rhs: Tree)(next: Scope => R)(using e: Scope): R =
    val key = d.s.key
    val hint = key.takeWhile(_ != '#')
    bind(expr(rhs), hint)(v =>
      if !d.flags.contains("Mutable") then next(e.having(key, Bound.Plain(v)))
      else
        val cell = does(alg.newVar(Defined.tyClass(d.ty).fold("<var>")("<var>:" + _), v))
        bind(cell, hint)(r => next(e.having(key, Bound.Held(r)))))

  private def assigned(to: Tree, rhs: Tree)(using e: Scope): R = to match
    case Ident(s: Sym.Local)                => e.bound.get(s.key) match
      case Some(Bound.Held(cell, _)) => bind(expr(rhs), "value")(v => does(alg.setVar(cell, v)))
      case None if e.capturing       =>
        bind(expr(rhs), "value")(v => does(alg.setVar(alg.captured(s.key), v)))
      case _                         => abort(s"an assignment to what is no variable: ${s.key}")
    case Ident(Sym.Member(owner, name, _))  =>
      bind(thisOf(owner), "this")(on => bind(expr(rhs), "value")(v => does(alg.setField(on, name, v))))
    case Ident(Sym.NoSym)                   => abort("an assignment to nothing")
    case Select(on, Sym.Member(_, name, _)) =>
      bind(expr(on), "on")(o => bind(expr(rhs), "value")(v => does(alg.setField(o, name, v))))
    case _                                  => abort("an assignment to what is neither a variable nor a field")
