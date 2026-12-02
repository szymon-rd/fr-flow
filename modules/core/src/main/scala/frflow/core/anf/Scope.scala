package frflow.core.anf

/** Code that is not normalised: the function it is in is left out, and a call of it may do anything. */
final class Refused(val why: String) extends RuntimeException(why)

/** What an expression is once normalised: a value that nothing has to be done for, or a statement. */
enum Result[A, S]:
  case Value(a: A)
  case Computation(s: S)

/** What a name in scope is bound to: a value read as it is; one read through what holds it (a `var`, a
  * parameter passed by name); a function written in the code, with its definition. `inherited`: the binding is
  * only what the function captured under the same key.
  */
enum Bound[A]:
  case Plain(a: A, inherited: Boolean = false)
  case Held(a: A, inherited: Boolean = false)
  case Made(a: A, d: Tree.DefDef, inherited: Boolean = false)

  def atom: A = this match
    case Plain(a, _)   => a
    case Held(a, _)    => a
    case Made(a, _, _) => a

  def isInherited: Boolean = this match
    case Plain(_, i)   => i
    case Held(_, i)    => i
    case Made(_, _, i) => i

  /** The same binding, read of what the function captured. */
  def capturedAs(a: A): Bound[A] = this match
    case Plain(_, _)   => Plain(a, inherited = true)
    case Held(_, _)    => Held(a, inherited = true)
    case Made(_, d, _) => Made(a, d, inherited = true)

/** The names of one function: each is bound once. */
final class Names:
  private var last = 0

  def fresh(hint: String): String =
    last += 1
    s"${Plain(hint)}_$last"

/** Where a tree is normalised: what each key in scope is bound to, whether the function captures variables
  * (those its maker captured are then looked up when the code runs), and the function's names.
  */
final case class Env[A](bound: Map[String, Bound[A]], capturing: Boolean, names: Names):
  def having(key: String, b: Bound[A]): Env[A] = copy(bound = bound + (key -> b))
  def havingAll(of: List[(String, Bound[A])]): Env[A] = copy(bound = bound ++ of)

  /** What a closure, a thunk or an object made here captures: every binding but those this function only
    * captured itself, which are captured with them.
    */
  def captures: Captures[A] =
    val own = bound.toList.sortBy(_._1).filterNot((_, b) => capturing && b.isInherited)
    Captures(own.map((k, b) => k -> b.atom), capturing)
