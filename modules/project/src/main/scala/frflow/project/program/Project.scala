package frflow.project.program

import frflow.core.name.RelPath
import frflow.project.port.RocqLibrary
import frflow.testing.derive.Settings

/** A project as the shell reads it: the directories holding its sources (the files its nodes are written in and
  * govern), the seed its searches draw from, and FrFlow's Rocq library its proofs load.
  */
final case class Project(sources: List[RelPath], settings: Settings, library: RocqLibrary)
