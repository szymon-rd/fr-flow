package frflow.core.analysis

import frflow.core.analysis.outside.{Outsides, Premise, Premises, Reads}
import frflow.core.analysis.outside.Scope
import frflow.core.analysis.resolution.{Constrained, SaysWhat}
import frflow.core.code.Code
import frflow.core.consistency.{Consistency, Group, Standing, Vacuity}
import frflow.core.name.{NodeId, SymbolName}
import frflow.core.spec.{Range, Statement}
import frflow.core.Theory
import frflow.core.ty.Ty

/** How a statement is checked, derived from its formula, its place and what defines each Definition it mentions
  * (owner §15): what `show` lists beside it, so a reader sees every way it is held to account. Several apply to
  * one statement.
  */
enum Checking:
  /** Proven from its parts (`complete`). */
  case FromParts(parts: List[NodeId])
  /** Checked against what gives a Definition it mentions its meaning: proven code (`impl`), a fixed value
    * (substituted), a value provided where the code runs (stated for every one).
    */
  case AgainstCode(definition: SymbolName, code: Code)
  /** Says what these Declarations are (2.7): the proven code of `code` stands in it for its Definitions; nothing is
    * proven of that code from it.
    */
  case SaysWhatIs(declarations: List[SymbolName], code: List[(SymbolName, Code)])
  /** The rules it uses (2.4): each below it, or an assumption of `always` it lists, with whether it takes it (a
    * hypothesis on a value it is about). None is a part of its step.
    */
  case Rules(rules: List[(NodeId, Boolean)])
  /** Taken as a hypothesis by the proofs of code calling the Definitions it mentions. */
  case AssumedByCallers(definitions: List[SymbolName])
  /** `always[T]`: met where a value of `ty` is made (each of `makers`' results, proven), entering values by the
    * outside facts it rests on; a hypothesis on every value of `ty` for the prover.
    */
  case WhereMade(ty: Ty, makers: List[SymbolName])

  /** A fact about the outside its check rests on, and the assumption saying it. */
  case RestsOn(premise: Premise, assumption: Option[NodeId])
  /** At the bottom: shown consistent with the statements sharing its open values (`consistent`). */
  case Consistent(group: List[NodeId], standing: Standing)
  /** Shown not vacuous: its `always` admits a value, its conditions can hold. */
  case Possible(shown: List[Vacuity])
  /** Trusted: an outside system's promise. */
  case Trusted
  /** Nothing checks it yet: no parts, no code. */
  case Unchecked

object Checking:
  def of(t: Theory, id: NodeId): List[Checking] = t.node(id).map(_.statement).toList.flatMap {
    case s @ Statement.Assumption(_) =>
      Trusted :: ruled(t, id, s) ++ callers(t, id) ++ bottom(t, id) ++ possible(t, id)
    case s @ Statement.Claim(_, _)   =>
      claimed(t, id, s) ++ rules(t, id) ++ rests(t, id) ++ bottom(t, id) ++ possible(t, id)
    case Statement.Design(_)         => Nil
  }

  private def claimed(t: Theory, id: NodeId, s: Statement): List[Checking] = s.range.toList.flatMap {
    case Range.Possible if SaysWhat.is(t, id) =>
      List(SaysWhatIs(SaysWhat.declarations(t, id), Constrained.of(t, id).flatMap(d =>
        t.code.attached.get(d).map(_.code).filter(_.coded).map(d -> _))))
    case Range.Possible =>
      val code = Constrained.of(t, id).flatMap(d => t.code.attached.get(d).map(a => AgainstCode(d, a.code)))
      val parts = t.refinement.parts(id)
      val fromParts = Option.when(parts.nonEmpty && SaysWhat.checkedAgainst(t, id).isEmpty)(FromParts(parts)).toList
      fromParts ++ code ++ callers(t, id) match
        case Nil  => List(Unchecked)
        case some => some
    case _              => ruled(t, id, s)
  }

  /** How a rule is met: where its values are made. */
  private def ruled(t: Theory, id: NodeId, s: Statement): List[Checking] = s.range.toList.flatMap {
    case Range.Made(ty) => List(WhereMade(ty, Scope.of(t, id)))
    case Range.Possible => Nil
  }

  /** The rules below it and the assumptions of `always` it lists, each with whether it takes it. */
  private def rules(t: Theory, id: NodeId): List[Checking] =
    val listed = t.refinement.assumed(id).filter(p => t.node(p).exists(_.statement.rule))
    val rs = (t.refinement.rules(id) ++ listed).distinct
    Option.when(rs.nonEmpty)(Rules(rs.map(r => r -> Reads.takes(t, id, r)))).toList

  /** Nothing checks the statement: its parts do not prove it, and no proven code or value is checked against it. */
  def unchecked(t: Theory, id: NodeId): Boolean = of(t, id).contains(Unchecked)

  private def rests(t: Theory, id: NodeId): List[Checking] =
    Premises.of(t, id).map(p => RestsOn(p, Outsides.assumed(t, id, p)))

  private def bottom(t: Theory, id: NodeId): List[Checking] = Consistency.of(t).collect {
    case g @ Group.Sharing(ids, _, _, _, _) if ids.contains(id) => Consistent(ids, g.standing)
    case g @ Group.Premises(ids, _, _) if ids.contains(id)      => Consistent(ids, g.standing)
  }

  private def possible(t: Theory, id: NodeId): List[Checking] =
    val shown = Consistency.vacuity(t).filter {
      case Vacuity.Inhabited(n, _)      => n == id
      case Vacuity.Satisfiable(n, _, _) => n == id
    }
    Option.when(shown.nonEmpty)(Possible(shown)).toList

  /** The Definitions it mentions, which code may call (a Declaration is never called). */
  private def callers(t: Theory, id: NodeId): List[Checking] =
    val called = Constrained.of(t, id).filterNot(Constrained.isDeclaration(t, _))
    Option.when(called.nonEmpty)(AssumedByCallers(called)).toList
