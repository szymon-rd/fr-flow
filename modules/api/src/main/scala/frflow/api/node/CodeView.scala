package frflow.api.node

import frflow.core.analysis.Shown

/** How a node's code is shown to meet it, piece by piece (`Shown`). */
final case class CodeView(shown: Shown)
