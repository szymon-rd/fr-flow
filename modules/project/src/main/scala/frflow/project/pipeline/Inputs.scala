package frflow.project.pipeline

import frflow.core.name.RelPath
import frflow.decision.ledger.Counted
import frflow.testing.derive.Settings
import java.time.Instant

/** What a run reads, each once, through the algebras (`program.ReadInputs`): the ledger as it counts (with the
  * decisions that do not, and why), what earlier runs recorded, what Rocq reads beside the generated modules (the
  * proof files and FrFlow's library), the project's sources, the time, and the seed the searches draw from (which
  * the environment may give).
  */
final case class Inputs(ledger: Counted, recorded: Recorded, proofs: ProofSources, sources: Map[RelPath, String],
    now: Instant, settings: Settings)
