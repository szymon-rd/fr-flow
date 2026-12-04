package frflow.eval

import scala.util.control.NoStackTrace

/** Thrown by a host function the evaluator builds (a lambda's, a Definition's define) where it has no Scala value
  * for its arguments: a host function has no `Either` to return.
  */
final class NotEvaluated(val error: EvalError) extends RuntimeException(error.toString), NoStackTrace
