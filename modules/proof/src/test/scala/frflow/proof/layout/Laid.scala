package frflow.proof.layout

import frflow.core.analysis.resolution.Resolved
import frflow.core.consistency.Vacuity
import frflow.core.example.Example
import frflow.proof.audit.ProverModules
import frflow.proof.audit.Obligations
import frflow.proof.prover.ast.ProverModule
import frflow.proof.obligation.{Constant, NodeObligations, Obligation}
import frflow.proof.terms.TermTable
import frflow.proof.whole.{ExampleGoals, Joint, Possible}

/** A theory's Rocq: its nodes' obligations, those of the theory as a whole (with the values a witness search found),
  * and every module `ProverModules` lays out.
  */
final class Laid(r: Resolved, found: Map[Vacuity, List[Constant]], examples: List[Example]):
  lazy val table: TermTable = TermTable.of(r)
  lazy val nodes: List[NodeObligations] = Obligations.of(r, table, Set.empty)
  lazy val whole: List[Obligation] =
    Joint.of(r, Set.empty) ++ Possible.of(r, found, Set.empty) ++ ExampleGoals.of(r, examples, Set.empty)
  lazy val modules: List[ProverModule] = ProverModules.of(r, table, nodes, whole)
  def obligations: List[Obligation] = owned.map(_._2)
  def kb: String = r.theory.name.value
  /** Each obligation with the prefix of the modules it is stated and proven in: its node's, or the whole theory's. */
  def owned: List[(String, Obligation)] =
    val kb = s"FrFlowGen.${r.theory.name.value}."
    nodes.flatMap(o => (o.required ++ o.tried).map(s"$kb${o.node.value}." -> _)) ++ whole.map(s"${kb}Whole" -> _)
