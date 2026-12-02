package frflow.core.anf

import frflow.core.code.Datum

/** The variables a closure, a thunk or an object of a class written inside a method captures: each by its key,
  * and whether those the function that makes it captured itself are captured too.
  */
final case class Captures[A](entries: List[(String, A)], inherited: Boolean)

/** What a `try` does with what is thrown: the names of the exception and of its value, and the statement. */
final case class Handler[S](thrown: String, value: String, body: S)

/** The atoms of a function in A-normal form (`FrFlow/Code/Anf.v`, `atom`): what is named without anything being
  * done. `A` is what an atom is for one interpreter.
  */
trait Atoms[A]:
  def variable(name: String): A
  def unit: A
  def const(c: Datum): A
  def module(name: String): A
  def list(elems: List[A]): A
  /** A function written in the code, as a value: its definition, with the function that runs it in the place
    * of its body.
    */
  def closure(stub: Datum, captures: Captures[A]): A
  /** An argument passed by name: the function that evaluates it. */
  def thunk(function: Sym, captures: Captures[A]): A
  def captured(key: String): A

/** The statements (`stmt`): `S` is what a statement is for one interpreter. `ret` and `bind` are the unit and
  * the bind of a monad; `join` and `jump` a join point and a jump to it.
  */
trait Control[A, S]:
  def ret(a: A): S
  def bind(name: String, of: S, next: S): S
  def iff(test: A, yes: S, no: S): S
  def loop(test: S, body: S): S
  def join(name: String, shared: S, next: S): S
  def jump(name: String): S
  def tryy(body: S, handler: Option[Handler[S]], finalizer: Option[S]): S
  /** What an extractor gave, taken apart into as many parts as there are names. */
  def unapply(extracted: A, names: List[String], found: S, missed: S): S
  def abort(why: String): S

/** The operations that call (`prim`). */
trait Calls[A, S]:
  def callMethod(s: Sym, on: A, args: List[A]): S
  def callExtern(s: Sym, on: A, targs: List[Datum], args: List[A]): S
  def callOverride(s: Sym, on: A, targs: List[Datum], args: List[A]): S
  def applyClosure(f: A, args: List[A]): S
  def create(cls: String, captures: Captures[A], args: List[A]): S
  def init(cls: String, on: A, args: List[A]): S

/** The operations on fields, on variables of a method, and on objects of Scala. */
trait Memory[A, S]:
  def getField(on: A, name: String): S
  def setField(on: A, name: String, value: A): S
  def moduleObject(cls: String): S
  def newVar(cls: String, value: A): S
  def getVar(variable: A): S
  def setVar(variable: A, value: A): S

/** The operations that compare and test, and those that leave. */
trait Tests[A, S]:
  def equal(a: A, b: A): S
  def notEqual(a: A, b: A): S
  def sameReference(a: A, b: A): S
  def instanceOf(a: A, ty: Datum): S
  def cast(a: A, ty: Datum): S
  def returnFrom(a: A, method: String): S
  def rethrow(thrown: String): S
  def matchError: S

/** A-normal form, in final style: a function of the code is what these operations build, for any interpreter
  * (Flanagan, Sabry, Duba and Felleisen, PLDI 1993, for the form; Carette, Kiselyov and Shan, JFP 2009, for
  * the style). The interpreters: Rocq (`frflow.proof.rocq.RocqAnf`), the calls outside the code
  * (`OutsideCalls`), the closures made (`Closures`).
  */
trait Anf[A, S] extends Atoms[A], Control[A, S], Calls[A, S], Memory[A, S], Tests[A, S]

/** What a call runs a function by: a method by its definition, an initialiser by its class, a member computed
  * once by its definition, a lambda and a thunk by the name the value holds.
  */
enum FunctionKind:
  case Method(s: Sym)
  case Init(cls: String)
  case Lazy(s: Sym)
  case Lambda(s: Sym)
  case Thunk(s: Sym)

/** One function: its parameters and its body. A method and an initialiser are given the object and the
  * arguments; a member computed once the object; a lambda what it captures and the arguments; a thunk what it
  * captures.
  */
final case class AnfFunction[S](kind: FunctionKind, name: String, params: List[String], body: S)

/** The code of some files for one interpreter: every function that was normalised, and of each that was not,
  * why (a call of it may do anything).
  */
final case class Normalized[S](functions: List[AnfFunction[S]], refused: List[(String, String)])

/** Code in A-normal form, for every interpreter. */
type Code = [A, S] => Anf[A, S] => Normalized[S]

/** A name in the letters Rocq allows a name, not starting with a digit. */
object Plain:
  def apply(name: String): String =
    val letters = name.map(c => if c.isLetterOrDigit && c < 128 || c == '_' then c else '_')
    if letters.isEmpty || letters.head.isDigit then "v" + letters else letters
