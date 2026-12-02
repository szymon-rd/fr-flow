package frflow.core.anf

import frflow.core.code.Datum

/** An interpreter that gathers: a statement is the list of what its parts gathered, in the order the code
  * evaluates them. What an atom gathers, and what an operation adds, is said by the interpreter that extends
  * this one.
  */
trait Gathered[A, X] extends Anf[A, List[X]]:
  /** What an atom used in a statement gathers. */
  def in(a: A): List[X]

  private def all(atoms: List[A]): List[X] = atoms.flatMap(in)
  private def captured(c: Captures[A]): List[X] = c.entries.flatMap((_, a) => in(a))

  def ret(a: A): List[X] = in(a)
  def bind(name: String, of: List[X], next: List[X]): List[X] = of ++ next
  def iff(test: A, yes: List[X], no: List[X]): List[X] = in(test) ++ yes ++ no
  def loop(test: List[X], body: List[X]): List[X] = test ++ body
  def join(name: String, shared: List[X], next: List[X]): List[X] = shared ++ next
  def jump(name: String): List[X] = Nil
  def tryy(body: List[X], handler: Option[Handler[List[X]]], finalizer: Option[List[X]]): List[X] =
    body ++ handler.toList.flatMap(_.body) ++ finalizer.toList.flatten
  def unapply(extracted: A, names: List[String], found: List[X], missed: List[X]): List[X] =
    in(extracted) ++ found ++ missed
  def abort(why: String): List[X] = Nil

  def callMethod(s: Sym, on: A, args: List[A]): List[X] = in(on) ++ all(args)
  def callExtern(s: Sym, on: A, targs: List[Datum], args: List[A]): List[X] = in(on) ++ all(args)
  def callOverride(s: Sym, on: A, targs: List[Datum], args: List[A]): List[X] = in(on) ++ all(args)
  def applyClosure(f: A, args: List[A]): List[X] = in(f) ++ all(args)
  def create(cls: String, captures: Captures[A], args: List[A]): List[X] = captured(captures) ++ all(args)
  def init(cls: String, on: A, args: List[A]): List[X] = in(on) ++ all(args)

  def getField(on: A, name: String): List[X] = in(on)
  def setField(on: A, name: String, value: A): List[X] = in(on) ++ in(value)
  def moduleObject(cls: String): List[X] = Nil
  def newVar(cls: String, value: A): List[X] = in(value)
  def getVar(variable: A): List[X] = in(variable)
  def setVar(variable: A, value: A): List[X] = in(variable) ++ in(value)

  def equal(a: A, b: A): List[X] = in(a) ++ in(b)
  def notEqual(a: A, b: A): List[X] = in(a) ++ in(b)
  def sameReference(a: A, b: A): List[X] = in(a) ++ in(b)
  def instanceOf(a: A, ty: Datum): List[X] = in(a)
  def cast(a: A, ty: Datum): List[X] = in(a)
  def returnFrom(a: A, method: String): List[X] = in(a)
  def rethrow(thrown: String): List[X] = Nil
  def matchError: List[X] = Nil

/** The definitions of the closures a function makes, in order: what Rocq is given once, under a name, for the
  * values that hold them.
  */
object Closures extends Gathered[List[Datum], Datum]:
  def in(a: List[Datum]): List[Datum] = a
  def variable(name: String): List[Datum] = Nil
  def unit: List[Datum] = Nil
  def const(c: Datum): List[Datum] = Nil
  def module(name: String): List[Datum] = Nil
  def list(elems: List[List[Datum]]): List[Datum] = elems.flatten
  def closure(stub: Datum, captures: Captures[List[Datum]]): List[Datum] = stub :: captures.entries.flatMap(_._2)
  def thunk(function: Sym, captures: Captures[List[Datum]]): List[Datum] = captures.entries.flatMap(_._2)
  def captured(key: String): List[Datum] = Nil

  def of(code: Code): List[Datum] = code(this).functions.flatMap(_.body).distinct

/** The definitions from outside the code calls, each with the arguments it is given as thunks: what the
  * library has to say the same of (`Prims.takes`). An atom is whether it is a thunk.
  */
object OutsideCalls extends Gathered[Boolean, (Sym, List[Boolean])]:
  def in(a: Boolean): List[(Sym, List[Boolean])] = Nil
  def variable(name: String): Boolean = false
  def unit: Boolean = false
  def const(c: Datum): Boolean = false
  def module(name: String): Boolean = false
  def list(elems: List[Boolean]): Boolean = false
  def closure(stub: Datum, captures: Captures[Boolean]): Boolean = false
  def thunk(function: Sym, captures: Captures[Boolean]): Boolean = true
  def captured(key: String): Boolean = false

  /** The arguments given as thunks, up to the last that is one. */
  private def byName(args: List[Boolean]): List[Boolean] = args.reverse.dropWhile(!_).reverse

  override def callExtern(s: Sym, on: Boolean, targs: List[Datum], args: List[Boolean])
      : List[(Sym, List[Boolean])] = List(s -> byName(args))
  override def callOverride(s: Sym, on: Boolean, targs: List[Datum], args: List[Boolean])
      : List[(Sym, List[Boolean])] = List(s -> Nil)

  def of(code: Code): List[(Sym, List[Boolean])] = code(this).functions.flatMap(_.body).distinct
