package frflow.proof.terms

import cats.syntax.all.*
import frflow.core.analysis.ReadAs
import frflow.core.code.{Code, Effect, Method}
import frflow.core.name.SymbolName
import frflow.core.Theory
import frflow.core.ty.{DataType, Ty}
import frflow.core.vocab.SymbolType

/** A member of a structure as a method of the code read computes it (`FrFlow/Code/Computes.v`, `computed`): the
  * method, and how the object it is called on, each argument and its result are read as the member's typed values.
  */
final case class Computes(member: SymbolName, method: Method, holds: ReadAs, takes: List[ReadAs], gives: ReadAs)

object Computes:
  /** Of a word whose code is a method of a class read, where the structure's state is the record of that class's
    * objects and the state, every input and the result have a reading. None of any other word: it stands as its
    * define does.
    */
  def of(t: Theory, s: SymbolName): Option[Computes] =
    (t.code.attached.get(s).map(_.code), t.vocabulary.symbol(s).map(_.ty)).tupled.collect {
      case (Code.Computed(m, _, _, _), SymbolType.Typed(Ty.FnOf(state :: ins, out))) if owns(t, m, state) =>
        val read = ReadAs.of(t, _)
        (read(state), ins.traverse(read), result(m, state, out).flatMap(read)).mapN(Computes(s, m, _, _, _))
    }.flatten

  /** Every such word of the theory, by name. */
  def all(t: Theory): List[Computes] = t.code.attached.keys.toList.sortBy(_.value).flatMap(of(t, _))

  /** Whether the state is the record of the objects of the method's class. */
  private def owns(t: Theory, m: Method, state: Ty): Boolean = state match
    case Ty.Data(n) => t.vocabulary.dataType(n).exists {
        case DataType.Product(_, scala, _) => scala == m.owner
        case _                             => false
      }
    case _          => false

  /** What a call gives beside the state: a member that changes its structure gives it with the state after. */
  private def result(m: Method, state: Ty, out: Ty): Option[Ty] = (m.effect, out) match
    case (Effect.Asks, r)                               => Some(r)
    case (Effect.Changes, Ty.TupleOf(List(r, `state`))) => Some(r)
    case _                                              => None
