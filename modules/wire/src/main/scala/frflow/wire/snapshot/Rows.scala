package frflow.wire.snapshot

import frflow.core.analysis.Shown
import frflow.core.consistency.{Group, Standing, Witness}
import frflow.core.example.Example
import frflow.core.expr.{Side, Value}
import frflow.decision.content.{Content, FieldValue}
import frflow.eval.EvalError
import frflow.eval.run.OnCode
import frflow.proof.prover.lower.LowerObligation
import frflow.proof.verdict.{ObligationStatus, Result}

/** The one mapping from domain values to the export's rows, each written out here: a rename in the domain does not
  * move the export.
  */
object Rows:
  def content(c: Content): List[(String, FieldRow)] = c.fields.map((k, v) => k -> field(v))

  def field(v: FieldValue): FieldRow = v match
    case FieldValue.Text(t)    => FieldRow.Text(t)
    case FieldValue.Texts(ts)  => FieldRow.Texts(ts)
    case FieldValue.Record(fs) => FieldRow.Record(fs)

  def code(s: Shown): CodeRow = CodeRow(s.proven.map(_.value), Option.when(s.assumed)("assumption").toList)

  def example(e: Example, onClaims: Option[ObligationStatus], onCode: OnCode): ExampleRow =
    ExampleRow(e.name, if e.givens.nonEmpty then "checked in Scala only" else onClaims.fold("unchecked")(status),
      code(onCode))

  def group(g: Group.Sharing): GroupRow =
    GroupRow(g.statements.map(_.value), g.open.map(_.value), g.provided.map(_.value), g.witnesses.map(witness),
      standing(g.standing))

  def obligation(r: Result, statement: String): ObligationRow =
    ObligationRow(LowerObligation.name(r.name).text, status(r.status), statement)

  /** A value as today's `Example.show` writes it: `"text"`, `Some(x)`, `List(a, b)`, `Map(k -> v)`, `ctor(a, b)`. */
  def shown(v: Value): String = v match
    case Value.Bool(b)       => b.toString
    case Value.Num(n)        => n.toString
    case Value.Str(s)        => "\"" + s + "\""
    case Value.Unit          => "()"
    case Value.Data(c, Nil)  => c.value
    case Value.Data(c, fs)   => fs.map(shown).mkString(s"${c.value}(", ", ", ")")
    case Value.Many(xs)      => xs.map(shown).mkString("List(", ", ", ")")
    case Value.Maybe(x)      => x.fold("None")(y => s"Some(${shown(y)})")
    case Value.Pairs(es)     => es.map((k, x) => s"${shown(k)} -> ${shown(x)}").mkString("Map(", ", ", ")")
    case Value.Tuple(xs)     => xs.map(shown).mkString("(", ", ", ")")
    case Value.Inject(s, x)  => s"${if s == Side.Error then "Left" else "Right"}(${shown(x)})"

  private def code(c: OnCode): String = c match
    case OnCode.Holds           => "holds"
    case OnCode.Fails           => "fails"
    case OnCode.NotEvaluated(e) => s"not-evaluated: ${notEvaluated(e)}"
    case OnCode.Abstract(ds)    => s"abstract: ${ds.map(_.value).mkString(", ")}"
    case OnCode.Threw(m)        => s"threw: $m"
    case OnCode.BreaksRule(r)   => s"breaks: ${r.value}"

  private def witness(w: Witness): String = w match
    case Witness.Equation(s, from, _) => s"${s.value}: the equation of ${from.value}"
    case Witness.Bound(s, from, _)    => s"${s.value}: the bound of ${from.value}"
    case Witness.Missing(s)           => s"${s.value}: none"
    case Witness.Empty(s)             => s"${s.value}: the empty list"

  private def standing(s: Standing): String = s match
    case Standing.Witnessed      => "witnessed"
    case Standing.Unwitnessed(_) => "consistency not proven"

  private def notEvaluated(e: EvalError): String = e match
    case EvalError.Quantified  => "it quantifies"
    case EvalError.Unbound(s)  => s"${s.value} is not bound"
    case EvalError.NoDefine(d) => s"no define ${d.value}"
    case EvalError.NoCase      => "no arm for its case"

  /** As today's statuses are written (`not-shown`). */
  private def status(s: ObligationStatus): String = s match
    case ObligationStatus.Proven      => "proven"
    case ObligationStatus.Open        => "open"
    case ObligationStatus.Failed      => "failed"
    case ObligationStatus.Shown       => "shown"
    case ObligationStatus.NotShown    => "not-shown"
    case ObligationStatus.Unevaluated => "unevaluated"
    case ObligationStatus.Unchecked   => "unchecked"
    case ObligationStatus.Timeout     => "timeout"
