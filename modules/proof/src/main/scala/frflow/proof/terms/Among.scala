package frflow.proof.terms

import cats.syntax.all.*
import frflow.core.code.{Code, Effect, Method}
import frflow.core.name.SymbolName
import frflow.core.Theory

/** What holds of every call of a member made among other calls, as the code read runs
  * (`FrFlow/Code/Computes.v`, `among_all`): the member as its method computes it, and the methods a call of which
  * is a step of such a call.
  */
final case class Among(word: SymbolName, member: Computes, steps: List[Method])

object Among:
  /** Of a word that is one (`Code.Among`), where the member is one a method of the code read computes, and each
    * member a call of which may be a step is of a class given: those that are methods of the code read and
    * change their structure are the steps. None of any other word: no meaning is given it.
    */
  def of(t: Theory, s: SymbolName): Option[Among] =
    t.code.attached.get(s).map(_.code).collect { case Code.Among(member, steps) =>
      (Computes.of(t, member), steps.traverse(method(t, _))).mapN((m, ss) =>
        Among(s, m, ss.flatten.filter(_.effect == Effect.Changes)))
    }.flatten

  /** The method a word of a structure whose class is given is, if it is one (a member that is a field, or a
    * word for the member's calls among others, is none); nothing of a word of a structure no class is given for.
    */
  private def method(t: Theory, s: SymbolName): Option[Option[Method]] =
    t.code.attached.get(s).map(_.code).collect {
      case Code.Computed(m, _, _, _)             => Some(m)
      case Code.Proven(_) | Code.Among(_, _) | Code.Scheduled(_, _) => None
    }

  /** Every such word among `ss`. */
  def among(t: Theory, ss: List[SymbolName]): List[SymbolName] = ss.filter(of(t, _).nonEmpty)
