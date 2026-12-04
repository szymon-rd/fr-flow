package frflow.project.pipeline

import frflow.proof.verdict.Checks

/** What earlier runs recorded, reused while current: each node's check and the theory's own (`checks.json`, current
  * while its key is the one computed now).
  */
final case class Recorded(checks: Checks)

object Recorded:
  val none: Recorded = Recorded(Checks.none)
