package frflow.dsl.structure

import frflow.core.term.Bound
import frflow.core.term.language.Sym
import frflow.core.ty.Ty
import frflow.dsl.term.{RocqType, Lift, Notes, Term, TermSyntax}
import frflow.dsl.build.{Failure, Fault}
import frflow.dsl.vocab.{Called, Definition, Held, Stating}
import frflow.dsl.term.TermSyntax.{===, &&}
import scala.util.NotGiven

/** A member of a structure called in a statement (`limits.authorise(p)`). As a term it is what the call gives
  * (`result`, `current`), made on the structure as it stands, or as it is given (`in`). `after` is the structure once
  * the call is made: of a member that does not change it, the structure itself.
  *
  * A member that changes the structure takes steps: a class that holds no structure makes its change in one; a class
  * made of structures takes one for each call it makes of them. `steps` is each step taken: the structure as the step
  * found it and as it left it. A call stopped by a crash leaves the structure as one of its steps did. `among` is
  * the same call made among other calls, which may have changed the structure before each of its steps but the
  * first; `others` is what they did.
  */
final class Call[T, R] private (made: Call.Made[T], ran: Call.Ran[T, R])
    extends Term[R](ran.value.run)(using ran.value.rocqType):
  def result: Term[R] = this
  def current: Term[R] = this
  /** The structure once the call is made. */
  def after: Term[T] = ran.after
  /** The same call made on the structure as `state` has it (`limits.decided(id).in(limits.authorise(p).after)`). */
  def in(state: Term[T]): Call[T, R] = Call.over(made.copy(state = state))
  /** The same call made on the structure as the one that holds it has it: `holder` is a state of a structure
    * whose class is given this one's word (`ledger.posted(id).in(handler.handle(p).after)`), or holds a structure
    * whose class is, however far down.
    */
  def in[H <: String](holder: Term[State[H]])(using NotGiven[State[H] =:= T]): Call[T, R] =
    in(Call.heldIn[T](made.structure, holder, made.held))

  /** The same call made once `earlier` has been: `in(earlier.after)` (`links.resolve(c).following(links.remove(c))`).
    * Only this call is moved: a call written among its arguments is made where it was.
    */
  def following(earlier: Call[T, ?]): Call[T, R] = in(earlier.after)
  /** The same, after a call of the structure that holds this one (`ledger.total.following(handler.handle(p))`). */
  def following[H <: String](earlier: Call[State[H], ?])(using NotGiven[State[H] =:= T]): Call[T, R] =
    in(earlier.after)
  /** The same call made a second time, on the structure as this one left it: `in(after)`. */
  def again: Call[T, R] = in(after)
  /** The call made with what this one gives, on the structure as this one left it: `next(result).in(after)`
    * (`links.shorten(u).andThen(code => links.resolve(code))`). Only the call `next` gives is moved.
    */
  def andThen[S](next: Term[R] => Call[T, S]): Call[T, S] = next(this).in(after)
  /** The call leaves the structure as it found it: `after` is the state it was made on. */
  def changesNothing: Term[Boolean] = after === made.state
  /** What this call gives is what it gives once `earlier` has been made: `following(earlier) === this`. */
  def unchangedBy(earlier: Call[T, ?]): Term[Boolean] = following(earlier) === this
  /** The same, by a call of the structure that holds this one. */
  def unchangedBy[H <: String](earlier: Call[State[H], ?])(using NotGiven[State[H] =:= T]): Term[Boolean] =
    following(earlier) === this
  /** Made a second time, the call gives what it gave and leaves the structure as it left it:
    * `(again === this) && (again.after === after)`.
    */
  def isIdempotent: Term[Boolean] = (again === this) && (again.after === after)
  /** The same call made among other calls: `between` says how they left the structure before a step, by the step's
    * number (the second step's is 2); before a step it does not name, they did nothing. A claim over every
    * `between` holds however the call's steps interleave with other calls'.
    */
  def among(between: Term[Map[BigInt, T]]): Call[T, R] = Call.over(made.copy(between = Some(between)))
  /** What holds of the call made among other calls, whatever they do: `holds` of every such call
    * (`handler.handle(p).amongOthers(run => run.steps.forall(step => …))`). Of a member that does not change
    * the structure, of the call itself.
    */
  def amongOthers(holds: Call[T, R] => Term[Boolean]): Term[Boolean] =
    if made.member.changes then Call.amongOthers(made, holds) else holds(this)
  /** Each step the call takes, in order: the structure as the step found it, and as it left it. */
  def steps: Term[List[(T, T)]] = TermSyntax._1(traces)(using made.steps)
  /** What other calls did before each step but the first: the structure as the call last left it, and as they left
    * it. Of a call not made `among` others, they did nothing: each pair is of one state.
    */
  def others: Term[List[(T, T)]] = TermSyntax._2(traces)(using made.steps)
  private def traces: Term[Call.Traces[T]] =
    ran.traces.getOrElse(Call.over[T, R](made.copy(between = Some(made.nobody))).traces)

object Call:
  /** What a call did among other calls: its steps, and what the others did before each (`steps`, `others`). */
  type Traces[T] = (List[(T, T)], List[(T, T)])

  /** A call as written: the structure's Definition, the member, the state it is made on, what it is given, and,
    * made among other calls, their schedule. `T` is what the structure's states are typed by (`State`).
    */
  private final case class Made[T](structure: StructureDeclaration[?], called: String, state: Term[T],
      args: List[Term[?]], held: Held, between: Option[Term[Map[BigInt, T]]] = None):
    given RocqType[T] = structure.rocqType.asInstanceOf[RocqType[T]] // the structure's type, by its name
    val steps: RocqType[List[(T, T)]] = RocqType[List[(T, T)]]
    val schedule: RocqType[Map[BigInt, T]] = RocqType[Map[BigInt, T]]
    val member: Member = structure.members.find(_.name == called).getOrElse(
      throw IllegalStateException(s"FrFlow bug: ${structure.name.value} has no member $called"))
    /** The schedule in which no other call does anything. */
    def nobody: Term[Map[BigInt, T]] = Lift.constant(Map.empty[BigInt, T])

  /** What a call gives: its value, the structure after it, and, made among other calls, what was done. */
  private final case class Ran[T, R](value: Term[R], after: Term[T], traces: Option[Term[Traces[T]]])

  /** A member called on the structure as the statement reads it, with what the statement gives it: terms, or
    * values a term is made of.
    */
  def of(structure: StructureDeclaration[?], called: String, st: Stating, args: List[Any]): Call[Any, Any] =
    over(Made[Any](structure, called, st.standing(structure).asInstanceOf[Term[Any]], args.map {
      case t: Term[?] => t
      case other      => throw IllegalStateException(s"FrFlow bug: $called given $other, which is no term")
    }, st.held))

  private def over[T, R](made: Made[T]): Call[T, R] =
    import made.given
    given RocqType[R] = made.member.result.asInstanceOf[RocqType[R]]
    val args = made.state :: made.args
    new Call(made, (made.member.changes, made.between) match
      case (false, _)            => Ran(applied[R](made.structure.member(made.called), args), made.state, None)
      case (true, None)          =>
        val did = applied[(R, T)](made.structure.member(made.called), args)
        Ran(TermSyntax._1(did), TermSyntax._2(did), None)
      case (true, Some(between)) =>
        val did = applied[((R, T), Traces[T])](made.structure.among(made.called), made.state :: between :: made.args)
        Ran(TermSyntax._1(TermSyntax._1(did)), TermSyntax._2(TermSyntax._1(did)), Some(TermSyntax._2(did))))

  /** What is asked of every call made among others: the member's word for it (`StructureDeclaration.amongOthers`)
    * on the state, the arguments, and `holds` as a function of what such a call gives and does.
    */
  private def amongOthers[T, R](made: Made[T], holds: Call[T, R] => Term[Boolean]): Term[Boolean] =
    type Run = ((R, T), Traces[T])
    import made.given
    given RocqType[R] = made.member.result.asInstanceOf[RocqType[R]]
    val run = RocqType[Run]
    val among = (did: Term[Run]) => holds(new Call(made, Ran(TermSyntax._1(TermSyntax._1(did)),
      TermSyntax._2(TermSyntax._1(did)), Some(TermSyntax._2(did)))))
    val asked = Term.noted[Run => Boolean](Notes.of(run.declares))([U[_]] => (s: Sym[U]) =>
      s.lam(Bound[Run]("run", run.ty))(Term.body(s, among)(using run)))(using
      RocqType.of(Ty.FnOf(List(run.ty), Ty.Bool), run))
    applied[Boolean](made.structure.amongOthers(made.called), made.state :: made.args ::: List(asked))

  /** A structure as the structure in the state `holder` holds it: by the one way down the model has from a
    * structure of the holder's type (`held`), through the structures it holds in turn. Where the model has none
    * (a statement read before its model is known), as what the holder's own class would hold: the model says if
    * no such word has a meaning.
    */
  def heldIn[T](structure: StructureDeclaration[?], holder: Term[?], held: Held): Term[T] =
    held.ways(structure.name)((_, via) => Held.ends(via)._1 == holder.rocqType.ty) match
      case List(way) => through(way, holder).asInstanceOf[Term[T]]
      case Nil       =>
        applied[T](StructureDeclaration.held(holder.rocqType, structure.name, structure.rocqType), List(holder))(
          using structure.rocqType.asInstanceOf[RocqType[T]])
      case several   => throw Failure(Fault.HeldTwice(structure.name.value, several.map(_.through.map(_.name.value))))

  /** What the structure in `state` holds along a way down: each word applied in turn. */
  def through(way: Held.Way, state: Term[?]): Term[?] = way.through.foldLeft(state)((s, via) =>
    applied[Any](via, List(s))(using State.typed[Any](Held.ends(via)._2 match
      case frflow.core.ty.Ty.Data(name) => name.value
      case other                        => other.toString)))

  /** A Definition applied to arguments whose number its type gives: what `Definition.apply` makes of one whose
    * type Scala knows.
    */
  def applied[R: RocqType](d: Definition[?], args: List[Term[?]]): Term[R] =
    val f = d.curried[Any](using d.rocqType.asInstanceOf[RocqType[Any]])
    new Called[R](d.name, args, [U[_]] => (s: Sym[U]) => args.foldLeft(f.run(s))((g, a) =>
      s.app[Any, Any](g.asInstanceOf[U[Any => Any]], a.run(s).asInstanceOf[U[Any]])).asInstanceOf[U[R]])
