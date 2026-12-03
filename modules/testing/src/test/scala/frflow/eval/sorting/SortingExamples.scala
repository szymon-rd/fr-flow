package frflow.eval.sorting

import frflow.*
import scala.annotation.experimental

/** Merge sort at work: numbers out of order, numbers twice, and none. */
@experimental class SortingExamples extends FrFlowExamples(SortingModel.model):
  import Sorting.MergeSort
  import SortingModel.sorter

  private val merging = sorter.holding(MergeSort())

  example("numbers out of order come out least first"):
    sorter.sort(List[BigInt](3, 1, 2)).in(merging) is List[BigInt](1, 2, 3)

  example("a number given twice is kept twice"):
    sorter.sort(List[BigInt](2, 1, 2)).in(merging) is List[BigInt](1, 2, 2)

  example("no numbers come out as none"):
    sorter.sort(List.empty[BigInt]).in(merging) is List.empty[BigInt]
