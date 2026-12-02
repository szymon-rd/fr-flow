package frflow.core.anf

import frflow.core.code.Datum

/** What makes a function of its own: a lambda or a local `def`, an argument passed by name. And an object
  * made, whose class's initialiser is one.
  */
private[anf] trait NormalizeFunctions[A, S] extends NormalizeCalls[A, S]:
  import Tree.*

  /** An object made. One of a class written inside a method captures the variables in scope. */
  def construct(ty: Datum, ctor: Sym, targs: List[Datum], args: List[Given])(using e: Scope): R =
    Defined.tyClass(ty) match
      case None      => abort("an object made of a type that is no class")
      case Some(cls) => table.classOf(cls) match
        case Some(c) =>
          val byName = c.ctor match
            case d: DefDef => Defined.params(d).map(Defined.byName)
            case _         => Nil
          val captures = if cls.contains('#') then e.captures else Captures[A](Nil, inherited = false)
          evaluated(byName, args)(vs => does(alg.create(cls, captures, vs)))
        case None    =>
          val signature = ctor match
            case Sym.Member(_, _, sig) => sig
            case _                     => "()"
          outside(Sym.Member(cls, "<init>", signature), alg.unit, targs, args)

  /** A function written in the code, as a value: its definition, with the function that runs it in the place of
    * its body, and what it captures.
    */
  def function(d: DefDef, group: List[DefDef])(using e: Scope): A =
    d.rhs.foreach { body =>
      val names = Names()
      val params = Defined.params(d).map(p => (p, names.fresh(p.s.key.takeWhile(_ != '#'))))
      val siblings = group.map(g => g.s.key -> Bound.Made(sibling(g), g))
      val inner = inside(e, names).havingAll(siblings).havingAll(params.map(parameter))
      val name = s"fn_${Plain(d.s.key)}_${numbered()}"
      nested += AnfFunction(FunctionKind.Lambda(nameOf(d)), name, params.map(_._2), stmt(expr(body)(using inner)))
    }
    alg.closure(Defined.stub(d.data, nameOf(d)), e.captures)

  /** A function of the same block, as the function being normalised sees it: with what that one captured. */
  private def sibling(g: DefDef): A =
    alg.closure(Defined.stub(g.data, nameOf(g)), Captures(Nil, inherited = true))

  /** The name a lambda's function is found by: the class it is written in and its own name. A name made inside
    * a method is one definition's within its file, and a class is in one file.
    */
  private def nameOf(d: DefDef): Sym.Local = d.s match
    case Sym.Local(name, id) => Sym.Local(s"$within $name", id)
    case other               => Sym.Local(s"$within ${other.key}", 0)

  /** A parameter in the scope of its function's body: one passed by name is read through the thunk. */
  def parameter(p: ValDef, x: String): (String, Bound[A]) =
    p.s.key -> (if Defined.byName(p) then Bound.Held(alg.variable(x)) else Bound.Plain(alg.variable(x)))

  /** An argument passed by name, as a value: a function of its own, with what it captures. */
  def thunk(t: Tree)(using e: Scope): A =
    val n = numbered()
    val name = Sym.Local("<by-name>", n)
    nested += AnfFunction(FunctionKind.Thunk(name), s"by_name_$n", Nil, stmt(expr(t)(using inside(e, Names()))))
    alg.thunk(name, e.captures)
