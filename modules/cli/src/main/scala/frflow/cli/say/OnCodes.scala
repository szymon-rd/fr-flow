package frflow.cli.say

import frflow.eval.EvalError
import frflow.eval.run.OnCode

/** What an example does on the code, in words. */
object OnCodes:
  def text(o: OnCode): String = o match
    case OnCode.Holds           => "the code holds it"
    case OnCode.Fails           => "the code does not hold it"
    case OnCode.NotEvaluated(e) => s"not evaluated: ${eval(e)}"
    case OnCode.Abstract(ds)    => s"it speaks of Declarations (${ds.map(_.value).mkString(", ")}): checked against " +
        "the claims only"
    case OnCode.Threw(m)        => s"the code threw: $m"
    case OnCode.BreaksRule(r)   => s"a value it gives breaks the rule ${r.value}: no code is given one"

  private def eval(e: EvalError): String = e match
    case EvalError.Quantified  => "it quantifies over a type"
    case EvalError.Unbound(s)  => s"nothing binds ${s.value}"
    case EvalError.NoDefine(d) => s"the define ${d.value} is missing"
    case EvalError.NoCase      => "a match has no arm for the value"
