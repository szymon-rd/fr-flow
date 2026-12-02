package frflow.core.staged

import frflow.core.code.Datum

/** The variables a function value, an argument by name or an object made inside a method keeps: each by its key,
  * then those of a scope the code was itself given (`rest`), if it was given one.
  */
final case class Kept(entries: List[(String, V)], rest: Option[String])

/** A value of staged code: a term of the prover of the machine's type of values. */
enum V:
  case Var(name: String)
  case Const(c: Datum)
  case Unit
  case Module(name: String)
  case ListOf(vs: List[V])
  /** A function made in the code: its definition, its unit's name in the place of its body, and the variables
    * it keeps.
    */
  case Closure(stub: Datum, kept: Kept)
  /** An argument passed by name: the unit that evaluates it, and the variables it keeps. */
  case Thunk(unit: Sym, kept: Kept)
  /** What a captured variable holds. */
  case Captured(scope: String, key: String)

/** What an operation of staged code is given. */
enum Arg:
  case Val(v: V)
  case Vals(vs: List[V])
  case Text(s: String)
  case Name(s: Sym)
  case Type(t: Datum)
  case Types(ts: List[Datum])
  case Count(n: Int)
  case Prog(p: P)
  case Scope(k: Kept)
  /** The arguments of a call that takes some unevaluated: each a value kept for later, or a program run now. */
  case Lazily(args: List[Either[V, P]])

/** A handler of what a `try` catches: the names of what was thrown and of its value, and what is done. */
final case class Handler(thrown: String, value: String, body: P)

/** A statement (`FrFlow/Code/Ir.v`, `stmt`): the code of a unit, with each operation named by the function of
  * `FrFlow/Code/Prims.v` that does it. What the tree says of names and of the scope is read here, once; what
  * depends on values when the code runs is left to the operations.
  */
enum P:
  /** The result: the unit of the monad. */
  case Return(v: V)
  case Bind(name: String, of: P, next: P)
  case Let(name: String, v: V, next: P)
  case Op(name: String, args: List[Arg])
  case If(test: V, yes: P, no: P)
  /** By what a pattern's parts are, if the value has them: named, then `found`; else `missed`. */
  case Unapply(of: P, names: List[String], found: P, missed: P)
  /** A join point: `p` under a name, run where `next` jumps to it. */
  case Join(name: String, p: P, next: P)
  case Jump(name: String)
  /** Code with no meaning here: anything may happen. */
  case Abort(why: String)
  /** The unit's parameters, named. */
  case Fun(names: List[String], body: P)
  case Try(body: P, handler: Option[Handler], finalizer: Option[P])

/** What a call runs a unit by: a method by its definition, an initialiser by its class, a value of a class
  * computed once by its definition, a function and an argument by name by the unit's name that the value holds.
  */
enum UnitKind:
  case Method(s: Sym)
  case Init(cls: String)
  case Lazy(s: Sym)
  case Function(s: Sym)
  case ByName(s: Sym)

/** The statement of one unit. A method and an initialiser are given the object and the arguments; a value
  * computed once the object; a function the variables it keeps and the arguments; an argument by name the
  * variables it keeps.
  */
final case class StagedUnit(kind: UnitKind, name: String, body: P)

/** The code of some files as statements: every unit that was read into one; of each that was not, why (a call
  * of it may do anything); and the definitions from outside the units call, each with the arguments it was
  * taken to take unevaluated.
  */
final case class StagedCode(
    units: List[StagedUnit], unstaged: List[(String, String)], outside: List[(Sym, List[Boolean])])

/** A name in the letters Rocq allows a name, not starting with a digit. */
object Plain:
  def apply(name: String): String =
    val letters = name.map(c => if c.isLetterOrDigit && c < 128 || c == '_' then c else '_')
    if letters.isEmpty || letters.head.isDigit then "v" + letters else letters
