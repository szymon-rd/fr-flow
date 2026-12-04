package frflow.testing.derive

import frflow.core.example.Given
import frflow.core.expr.Value

/** One generated case of a call: its inputs, and the values its code is given that wiring does not make, as data,
  * so a case that refutes a step is shown as it is.
  */
final case class Case(inputs: List[Value], givens: List[Given])
