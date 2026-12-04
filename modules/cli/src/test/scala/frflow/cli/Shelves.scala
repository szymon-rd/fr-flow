package frflow.cli

import frflow.*
import frflow.api.fixture.Shelf.{Before, d}

/** The API suites' shelf, changed as the CLI's suites need it. */
object Shelves:
  /** The part taken out of the model. */
  object Fewer:
    val kb = FrModel("Shelf")(Before.nonNegative).defining(d.provided)

  /** Nothing yet. */
  object Empty:
    val kb = FrModel("Toy")()
