package frflow.proof.audit

import frflow.core.analysis.resolution.Resolved
import frflow.proof.audit.Audit
import frflow.proof.layout.{Lowering, NodeModules, RootImplModule, VocabularyModules, WholeModule}
import frflow.proof.prover.ast.ProverModule
import frflow.proof.rocq.{CodeModules, LabelModules, ReadingsModule}
import frflow.proof.obligation.{NodeObligations, Obligation}
import frflow.proof.terms.TermTable

/** The modules of a FrModel, from the resolved theory and its obligations, each audited (`Audit`: a FrFlow
  * bug if a term built is ill-formed or an obligation the theory asks is missing). Pure; `project` writes the files
  * (and only those that changed) and runs Rocq on them.
  */
object ProverModules:
  def of(r: Resolved, table: TermTable, obligations: List[NodeObligations], whole: List[Obligation])
      : List[ProverModule] =
    val l = Lowering(r, table)
    val labels = LabelModules.of(l).toList
    Audit.checked(r, obligations.flatMap(o => o.required ++ o.tried) ++ whole, CodeModules.of(l) ++
      ReadingsModule.of(l).toList ++ labels ++ VocabularyModules.of(l, labels.map(_.name)) ++
      obligations.flatMap(NodeModules.of(l, _)) ++ RootImplModule.of(l).toList ++
      (if whole.isEmpty then Nil else WholeModule.of(l, whole)) ++ WholeModule.checks(l, whole).toList ++
      WholeModule.audit(l, whole).toList)
