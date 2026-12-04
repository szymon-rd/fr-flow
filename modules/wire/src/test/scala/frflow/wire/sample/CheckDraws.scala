package frflow.wire.sample

import frflow.core.expr.{Side, Value}
import frflow.core.name.{CtorName, NodeId}
import frflow.proof.obligation.{ObligationName, TryKind}
import frflow.proof.reading.{Diagnostic, NotAllowed}
import frflow.proof.verdict.{CheckKey, CheckStatus, Checks, Finding, NodeCheck, ObligationStatus, Result, WholeCheck}
import frflow.wire.sample.Draws.*
import org.scalacheck.{Arbitrary, Gen}

/** Checks: every obligation name, try, rule, finding and value. */
object CheckDraws:
  private val small = Gen.choose(-2, 12)

  val tryKind: Gen[TryKind] = Gen.oneOf(node.map(TryKind.Needed(_)), Gen.oneOf(TryKind.Vacuous, TryKind.Restates,
    TryKind.Clash, TryKind.Unsat, TryKind.Idle), Gen.zip(node, small).map(TryKind.RestatesConjunct(_, _)))

  val obligation: Gen[ObligationName] = Gen.oneOf(
    Gen.oneOf(ObligationName.Complete, ObligationName.Feasible, ObligationName.Impl, ObligationName.RootImpl),
    word.map(ObligationName.Made(_)), tryKind.map(ObligationName.Tried(_)),
    small.map(ObligationName.Consistent(_)),
    node.map(ObligationName.Inhabited(_)), Gen.zip(node, small).map(ObligationName.Satisfiable(_, _)),
    small.map(ObligationName.Example("GrantedExamples", _)), small.map(ObligationName.ExampleOpposite("Set1", _)))

  def value(depth: Int): Gen[Value] =
    val leaf = Gen.oneOf(Gen.oneOf(true, false).map(Value.Bool(_)), Arbitrary.arbitrary[BigInt].map(Value.Num(_)),
      text.map(Value.Str(_)), Gen.const(Value.Unit))
    if depth == 0 then leaf else
      val v = value(depth - 1)
      Gen.oneOf(leaf, Gen.zip(word, few(v)).map((c, fs) => Value.Data(CtorName(c), fs)), few(v).map(Value.Many(_)),
        Gen.option(v).map(Value.Maybe(_)), few(Gen.zip(v, v)).map(Value.Pairs(_)), few(v).map(Value.Tuple(_)),
        Gen.zip(Gen.oneOf(Side.values.toList), v).map(Value.Inject(_, _)))

  val diagnostic: Gen[Diagnostic] = Gen.zip(text, small, Gen.oneOf(true, false), text).map(Diagnostic(_, _, _, _))

  val rule: Gen[NotAllowed] = Gen.oneOf(Gen.oneOf(NotAllowed.Axiom, NotAllowed.Admit),
    text.map(NotAllowed.Import(_)), text.map(NotAllowed.LemmaImport(_)), text.map(NotAllowed.Command(_)))

  val finding: Gen[Finding] = Gen.oneOf(Gen.const(Finding.TimedOut),
    few(diagnostic).map(Finding.ModelDoesNotBuild(_)), few(Gen.zip(small, rule)).map(Finding.ProofNotAllowed(_)),
    few(diagnostic).map(Finding.LemmasDoNotBuild(_)), few(diagnostic).map(Finding.NotProven(_)),
    few(tryKind).map(Finding.Refuted(_)), few(text).map(Finding.DisallowedAxioms(_)),
    few(Gen.zip(word, value(2))).map(Finding.StepRefuted(_)))

  val result: Gen[Result] =
    Gen.zip(obligation, Gen.oneOf(ObligationStatus.values.toList), few(diagnostic)).map(Result(_, _, _))

  def check(id: NodeId): Gen[NodeCheck] = Gen.zip(hex, Gen.oneOf(CheckStatus.values.toList), few(result),
    few(finding), instant).map((key, status, rs, fs, at) => NodeCheck(id, CheckKey(key), status, rs, fs, at))

  /** Each check under its own node, as the file keys them. */
  val nodes: Gen[Map[NodeId, NodeCheck]] = few(node.flatMap(id => check(id).map(id -> _))).map(_.toMap)

  val whole: Gen[WholeCheck] =
    Gen.zip(hex, few(result), instant).map((key, rs, at) => WholeCheck(CheckKey(key), rs, at))

  /** The nodes' checks, and the theory's when it has one. */
  val checks: Gen[Checks] = Gen.zip(nodes, Gen.option(whole)).map(Checks(_, _))
