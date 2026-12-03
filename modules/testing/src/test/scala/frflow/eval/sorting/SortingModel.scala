package frflow.eval.sorting

import frflow.*
import scala.annotation.experimental

/** Merge sort as a structure: a Declaration of the sorter's trait, defined by its class, and what is claimed of it. */
@experimental object SortingModel:
  import Sorting.{MergeSort, Sorter}

  val sorter = Declaration[Sorter]("what puts numbers in order")

  val sortedAscends = Node.claim("What sorting gives is in ascending order: no number is above a later one.")(
    forall((numbers: Term[List[BigInt]]) => (numbers.length < BigInt(2147483648L)) implies
      sorter.sort(numbers).pairwise((earlier, later) => earlier <= later)))

  val model: FrModel = FrModel("Sorting")(sortedAscends, sorter.define(lifted[MergeSort]))
