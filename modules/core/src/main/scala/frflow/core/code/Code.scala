package frflow.core.code

import frflow.core.expr.Value
import frflow.core.name.{DefName, SymbolName}

/** What is known of the classes code mentions, read from their class files: the classes of the JDK whose objects
  * are known by their identity (they keep `Object`'s `equals`), the classes of what is thrown, the one method
  * of each interface a function can be taken as (`"java.lang.Runnable run "`), and the classes outside the JDK
  * that are below a class known by its identity, or are functions of Scala's (an object of the code may be of
  * one), and the classes above a Scala `object` the code names (that object is a value of them).
  */
final case class ClassFacts(identities: List[String], throwables: List[String], functions: List[String],
    heirs: List[String], objects: List[String]):
  def ++(more: ClassFacts): ClassFacts = ClassFacts((identities ++ more.identities).distinct.sorted,
    (throwables ++ more.throwables).distinct.sorted, (functions ++ more.functions).distinct.sorted,
    (heirs ++ more.heirs).distinct.sorted, (objects ++ more.objects).distinct.sorted)

object ClassFacts:
  val none: ClassFacts = ClassFacts(Nil, Nil, Nil, Nil, Nil)

/** A file of code read from its TASTy: its name, the tree it holds, and what is known of the classes it
  * mentions.
  */
final case class ReadUnit(name: String, tree: Datum, classes: ClassFacts)

/** What a call of a method may do to the object it is called on: it only asks of it, or it may change it. */
enum Effect:
  case Asks, Changes

/** A method of a class of the code read, as the code names it (`Member owner name signature`), and what a call of
  * it may do to its object.
  */
final case class Method(owner: String, name: String, signature: String, effect: Effect)

/** What evaluates in Scala a member a method of the code read computes: the define that says what the member's
  * body does; or, of a member whose body no define holds (a method that calls itself, a list taken apart), the
  * class itself, called on the JVM with the state and the inputs as Scala holds them.
  */
enum Evaluated:
  case ByDefine(define: DefName)
  case ByClass(call: List[Any] => Any)

/** What gives a Definition its meaning (owner §15): proven code (a define), a member of a class whose code is
  * read (`Computed`: what the method of that code computes, in every statement asked of the code; `evaluated` is
  * what evaluates it in Scala), plain Scala tested by properties, a value fixed in the
  * model, a value provided where the code runs (bound by examples, drawn by tests, passed in production), an
  * execution of code read from its TASTy as trees (`Executing`: every statement about it is stated of an
  * execution of that code, and Rocq says what that is), or what holds of every call of a member made among other
  * calls (`Among`: the member's word, and the words of the members a call of which is one of its steps).
  */
enum Code:
  case Proven(define: DefName)
  case Computed(method: Method, units: List[ReadUnit], evaluated: Evaluated)
  case Tested(runs: ScalaCode, calls: List[SymbolName])
  case Valued(value: Value)
  case Provided
  case Executing(units: List[ReadUnit])
  case Among(member: SymbolName, steps: List[SymbolName])

  /** The define that says what it gives, if any: proven code's, or the one a computed member is evaluated by. */
  def proven: Option[DefName] = this match
    case Proven(d)         => Some(d)
    case Computed(_, _, Evaluated.ByDefine(d)) => Some(d)
    case _                 => None

  /** Whether it is a member only the code read says what gives: no define evaluates it. */
  def codeAlone: Boolean = this match
    case Computed(_, _, Evaluated.ByClass(_)) => true
    case _                                    => false

  /** Whether proven code says what it gives: a define, or the code read alone. */
  def coded: Boolean = proven.nonEmpty || codeAlone

  /** The Scala code it runs, if any. */
  def scala: Option[ScalaCode] = this match
    case Tested(r, _) => Some(r)
    case _            => None
