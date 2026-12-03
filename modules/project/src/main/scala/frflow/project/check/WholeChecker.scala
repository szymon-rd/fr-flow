package frflow.project.check

import cats.data.NonEmptyList
import cats.effect.Clock
import cats.{Monad, Parallel}
import cats.syntax.all.*
import frflow.project.pipeline.Analysis
import frflow.project.port.Prover
import frflow.proof.layout.Layout
import frflow.proof.prover.ast.ModuleName
import frflow.proof.prover.lower.LowerObligation
import frflow.proof.obligation.{Discharge, Obligation, ObligationName}
import frflow.proof.reading.{Elaboration, ProofRules}
import frflow.proof.verdict.{Judge, ObligationStatus, ProverRun, Result, WholeCheck}

/** The theory's own check: `Whole.v` built and each consistency and vacuity obligation judged (proven when its
  * witnesses or FrFlow's automation meet it, or the developer's proof file `Proofs/<Model>/Whole.v` proves it,
  * owner §39; one nothing meets stays open, "consistency not proven" or "not shown"), and each example tried
  * against the claims beside it (shown or not), each in a module of its own, all built side by side; a module
  * Rocq did not run judges nothing; a proof is proven only with its audit, on the axioms allowed; a proof file
  * holding what it may not is failed. None when nothing is asked.
  * What is met through model lemmas (`Discharge.Modelled`) counts only when the shared lemmas hold what they may
  * and every one of them is proven: a lemma Rocq does not accept is given up where it is built, and would
  * stand as proven in what imports it.
  */
final class WholeChecker[F[_]: Monad: Parallel: Clock](prover: Prover[F]):
  def apply(a: Analysis): F[Option[WholeCheck]] =
    val layout = Layout(a.decided.theory.name)
    a.whole.toNel.traverse { asked =>
      (models(a, layout), built(a, layout.whole), tried(a, layout, asked.toList), authored(a, layout)).parTupled
        .flatMap((models, whole, checks, proofs) => Clock[F].realTimeInstant.map(at =>
          WholeCheck(a.keys.whole, asked.toList.map(o =>
            if o.discharge.modelled.nonEmpty && !models then unmodelled(o)
            else judged(o, whole, checks.get(o.name).flatten, proofs)), at)))
    }

  /** Each example's module, built side by side with the others. */
  private def tried(a: Analysis, layout: Layout, asked: List[Obligation]): F[Map[ObligationName, Ran]] =
    asked.map(o => o -> o.discharge.last).collect { case (o, Discharge.Attempt(_)) => o }.parTraverse(o =>
      built(a, layout.wholeCheck(LowerObligation.name(o.name).text)).map(o.name -> _)).map(_.toMap)

  /** Whether the shared lemmas stand: asked when something is met through a model lemma, built before what
    * imports them.
    */
  private def models(a: Analysis, layout: Layout): F[Boolean] =
    a.lemmas.filter(_ => a.whole.exists(_.discharge.modelled.nonEmpty)).fold(false.pure[F])(f =>
      prover.build(NonEmptyList.one(layout.lemmas)).map(Judge.lemmas(f, _).isEmpty))

  private def unmodelled(o: Obligation): Result = Result(o.name, o.discharge.last match
    case Discharge.Attempt(_) => ObligationStatus.NotShown
    case _                    => ObligationStatus.Open, Nil)

  private type Ran = Option[(ProverRun, Option[Elaboration])]

  /** A module's run, with what Rocq said of it; none when the model has no such module. */
  private def built(a: Analysis, name: ModuleName): F[Ran] =
    a.modules.find(_.name == name).traverse(_ => prover.build(NonEmptyList.one(name)).map(r =>
      r -> NodeRocq.generated(a, name, r)))

  /** The developer's proof file, as Rocq read it when building the audit of its proofs (which imports it), and the
    * audit; none when nothing asked is authored.
    */
  private def authored(a: Analysis, layout: Layout): F[Option[Authored]] =
    a.wholeProof.filter(_ => a.whole.exists(_.discharge == Discharge.Authored)).flatTraverse { f =>
      built(a, layout.wholeAudit).map(_.map((r, audit) => Authored(ProofRules.notAllowed(f).isEmpty,
        NodeRocq.said(layout.wholeProofs, f.source, List(layout.kb.value, "Whole", "Proofs"), r), audit)))
    }

  private def judged(o: Obligation, whole: Ran, checks: Ran, proofs: Option[Authored]): Result =
    o.discharge.last match
      case Discharge.Attempt(_) => ran(o, checks)(Judge.tried(o.name, _))
      case Discharge.Untried    => Result(o.name, ObligationStatus.NotShown, Nil)
      case Discharge.Authored   => proofs.fold(Result(o.name, ObligationStatus.Unchecked, Nil))(p =>
          if !p.allowed then Result(o.name, ObligationStatus.Failed, Nil)
          else p.proof.fold(Result(o.name, ObligationStatus.Unchecked, Nil))(e =>
            audited(o, Judge.required(o.name, e), p.audit)))
      case _                    => ran(o, whole)(e => audited(o, Judge.whole(o, e), Some(e)))

  private def ran(o: Obligation, in: Ran)(judge: Elaboration => Result): Result = in match
    case None                            => Result(o.name, ObligationStatus.Unchecked, Nil)
    case Some((ProverRun.TimedOut(_), _)) => Result(o.name, ObligationStatus.Timeout, Nil)
    case Some((_, None))                 => Result(o.name, o.discharge.last match
        case Discharge.Attempt(_) => ObligationStatus.NotShown
        case _                    => ObligationStatus.Unchecked, Nil)
    case Some((_, Some(e)))              => judge(e)

  /** Proven only with its audit, every axiom it rests on allowed; without one, not checked (fail closed). */
  private def audited(o: Obligation, r: Result, audit: Option[Elaboration]): Result =
    if r.status != ObligationStatus.Proven then r
    else audit.flatMap(_.axiomsOf(LowerObligation.name(o.name).text))
      .fold(r.copy(status = ObligationStatus.Unchecked))(as =>
        if as.forall(ProofRules.AllowedAxioms) then r else r.copy(status = ObligationStatus.Failed))
