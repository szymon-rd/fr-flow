package frflow.core.staged

import frflow.core.code.Datum

/** A call read into statements: what a member is, and which arguments it takes unevaluated, is read of the
  * table here.
  */
private[staged] trait StageCalls extends StageExprs:
  import Tree.*

  def applied(f: Tree, targs: List[Datum], args: List[Given])(using Env): P = f match
    case Apply(g, more)        => applied(g, targs, more.map(Right(_)) ++ args)
    case TypeApply(g, ts)      => applied(g, ts, args)
    case Select(New(ty), ctor) => construct(ty, ctor, targs, args)
    case Select(on, s)         => select(expr(on), s, targs, args)
    case Ident(s)              => ident(s, targs, args)
    case Typed(g, _)           => applied(g, targs, args)
    case _                     => P.Abort("a call of what is neither a name nor a member")

  /** The arguments of a call in order: one taken unevaluated is kept for later. */
  def evaluated(lazily: List[Boolean], args: List[Given])(next: List[V] => P)(using Env): P = args match
    case Nil       => next(Nil)
    case a :: rest =>
      val more = (v: V) => evaluated(lazily.drop(1), rest)(vs => next(v :: vs))
      (lazily.headOption.contains(true), a) match
        case (true, Right(t)) => more(byName(t))
        case (true, Left(_))  => refuse("a value given where an argument is taken unevaluated")
        case (_, Right(t))    => bind(expr(t), "arg")(more)
        case (_, Left(v))     => more(v)

  private def takenByName(d: DefDef): List[Boolean] = Defined.params(d).map(Defined.byName)

  def select(on: P, s: Sym, targs: List[Datum], args: List[Given])(using Env): P = s match
    case Sym.Member(owner, name, _) => table.kindOf(s) match
      case Kind.Method(d) => bind(on, "on")(v => evaluated(takenByName(d), args)(vs => called(s, v, vs)))
      case Kind.Field     => bind(on, "on")(v => op("get_field", value(v), Arg.Text(name)))
      case Kind.Lazy      => bind(on, "on")(v => called(s, v, Nil))
      case Kind.Module(c) => op("module_obj", Arg.Text(c))
      case Kind.Inner     => P.Abort(s"an object declared in a class, one for each object of the class: $name")
      case Kind.Outside   => universal(owner -> name)(on, targs, args).getOrElse(bind(on, "on")(v =>
        if table.implementedSomewhere(s) then evaluated(Nil, args) { vs =>
          calling(s, Nil)
          op("call_override", Arg.Name(s), value(v), Arg.Types(targs), Arg.Vals(vs))
        }
        else outside(s, v, targs, args)))
    case _                          => P.Abort("a member that is no member")

  private def called(s: Sym, on: V, args: List[V]): P = op("call_method", Arg.Name(s), value(on), Arg.Vals(args))

  def ident(s: Sym, targs: List[Datum], args: List[Given])(using e: Env): P = s match
    case Sym.Local(_, _) if args.isEmpty => read(s.key)
    case Sym.Local(_, _)                 => local(s, args)
    case Sym.Member(owner, name, _)      => table.kindOf(s) match
      case Kind.Module(c) => op("module_obj", Arg.Text(c))
      case Kind.Outside   =>
        universal(owner -> name)(P.Abort("nothing to compare"), targs, args)
          .getOrElse(outside(s, V.Unit, targs, args))
      case _              => select(thisOf(owner), s, targs, args)
    case Sym.NoSym                       => P.Abort("a name that names nothing")

  /** A function made in the code, called. */
  private def local(s: Sym, args: List[Given])(using e: Env): P = e.bound.get(s.key) match
    case Some(Bound.Made(f, d)) => evaluated(takenByName(d), args)(vs => op("apply_", value(f), Arg.Vals(vs)))
    case Some(_)                => P.Abort(s"a call of what is no function: ${s.key}")
    case None                   => (e.rest, table.localDef(within, s)) match
      case (Some(sc), Some(d)) => evaluated(takenByName(d), args)(vs =>
        op("apply_", value(V.Captured(sc, s.key)), Arg.Vals(vs)))
      case _                   => P.Abort(s"a function that is not in scope: ${s.key}")

  /** What is said of every value, and so is no method of a class. */
  private def universal(member: (String, String))(on: P, targs: List[Datum], args: List[Given])(using Env)
      : Option[P] =
    val (owner, name) = member
    val two = (compare: String) => bind(on, "left")(v => evaluated(Nil, args) {
      case List(w) => op(compare, value(v), value(w))
      case _       => P.Abort(s"a comparison with other than one argument: $name")
    })
    val typed = (test: String, otherwise: V => P) => bind(on, "on")(v => targs match
      case List(t) => op(test, value(v), Arg.Type(t))
      case _       => otherwise(v))
    if !Set("scala.Any", "java.lang.Object", "scala.AnyRef")(owner) then None
    else name match
      case "=="                              => Some(two("eq_"))
      case "!="                              => Some(two("ne_"))
      case "eq"                              => Some(two("ref_eq"))
      case "isInstanceOf"                    =>
        Some(typed("instance_of", _ => P.Abort("isInstanceOf with other than one type")))
      case "asInstanceOf" | "$asInstanceOf$" => Some(typed("cast", P.Return(_)))
      case _                                 => None

  /** The members of Scala's library that take an argument by name (`Library.pure`): what an option or an either
    * falls back to. That the library says the same of every definition the code calls is checked where the
    * staged code is (`Prims.takes`).
    */
  private def lazily(owner: String, name: String): List[Boolean] =
    val option = Set("scala.Option", "scala.Some", "scala.None$")(owner) && Set("getOrElse", "orElse", "fold")(name)
    val either = Set("scala.util.Either", "scala.util.Left", "scala.util.Right",
      "scala.util.Either$.LeftProjection")(owner) && name == "getOrElse"
    if option || either then List(true) else Nil

  /** `a && b` and `a || b`: the right side is evaluated only where the left does not decide (JLS 15.23, 15.24). */
  private def shortCut(name: String, on: V, right: Tree)(using Env): P =
    val decided = (b: Boolean) => P.Return(V.Const(Datum.of("CBool", Datum.Truth(b))))
    if name == "&&" then P.If(on, expr(right), decided(false)) else P.If(on, decided(true), expr(right))

  /** A definition from outside is called: noted, with the arguments it is taken to take unevaluated. */
  private def calling(s: Sym, taken: List[Boolean]): Unit = { val _ = called += (s -> taken) }

  /** A definition from outside called. */
  def outside(s: Sym, on: V, targs: List[Datum], args: List[Given])(using Env): P = s match
    case Sym.Member("scala.Boolean", name @ ("&&" | "||"), _) => args match
      case List(Right(right)) => shortCut(name, on, right)
      case _                  => P.Abort(s"$name with other than one argument")
    case Sym.Member(owner, name, _) =>
      calling(s, lazily(owner, name))
      evaluated(lazily(owner, name), args)(vs =>
        op("call_extern", Arg.Name(s), value(on), Arg.Types(targs), Arg.Vals(vs)))
    case _                   => P.Abort("a definition from outside that is no member")

  /** An object made. One of a class written inside a method keeps the variables in scope. */
  private def construct(ty: Datum, ctor: Sym, targs: List[Datum], args: List[Given])(using e: Env): P =
    Defined.tyClass(ty) match
      case None      => P.Abort("an object made of a type that is no class")
      case Some(cls) => table.classOf(cls) match
        case Some(c) =>
          val taken = c.ctor match
            case d: DefDef => takenByName(d)
            case _         => Nil
          val kept = if cls.contains('#') then e.kept else Kept(Nil, None)
          evaluated(taken, args)(vs => op("new_", Arg.Text(cls), Arg.Scope(kept), Arg.Vals(vs)))
        case None    =>
          val signature = ctor match
            case Sym.Member(_, _, sig) => sig
            case _                     => "()"
          outside(Sym.Member(cls, "<init>", signature), V.Unit, targs, args)

  /** A function made in the code, as a value: its definition, the name of its unit in the place of its body,
    * with what it keeps. Its body is that unit.
    */
  def function(d: DefDef, group: List[DefDef])(using e: Env): V =
    d.rhs.foreach { body =>
      val names = Names()
      val params = Defined.params(d).map(p => (p, names.fresh(p.s.key.takeWhile(_ != '#'))))
      val siblings = group.map(g =>
        g.s.key -> Bound.Made(V.Closure(Defined.stub(g.data, unitOf(g)), Kept(Nil, Some("sc"))), g))
      val inner = e.inside("sc", names).havingAll(siblings).havingAll(params.map(given_))
      val name = s"fn_${Plain(d.s.key)}_${numbered()}"
      nested += StagedUnit(UnitKind.Function(unitOf(d)), name, params.map(_._2), expr(body)(using inner))
    }
    V.Closure(Defined.stub(d.data, unitOf(d)), e.kept)

  /** The unit that runs a function made in the code, named by the class the function is written in and by its
    * own name: a name made inside a method is one definition's within its file, and a class is in one file.
    */
  private def unitOf(d: DefDef): Sym.Local = d.s match
    case Sym.Local(name, id) => Sym.Local(s"$within $name", id)
    case other               => Sym.Local(s"$within ${other.key}", 0)

  /** A parameter in the scope of its method's body: one taken unevaluated is read through what holds it. */
  def given_(p: ValDef, x: String): (String, Bound) =
    p.s.key -> (if Defined.byName(p) then Bound.Held(V.Var(x)) else Bound.Plain(V.Var(x)))

  /** An argument taken unevaluated, as a value: a unit of its own, with what it keeps. */
  def byName(t: Tree)(using e: Env): V =
    val n = numbered()
    val unit = Sym.Local("<by-name>", n)
    nested += StagedUnit(UnitKind.ByName(unit), s"by_name_$n", Nil, expr(t)(using e.inside("sc", Names())))
    V.Thunk(unit, e.kept)
