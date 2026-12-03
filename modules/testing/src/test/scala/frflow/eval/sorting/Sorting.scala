package frflow.eval.sorting

import scala.annotation.experimental

/** Numbers put in order by merge sort: methods that call themselves, and take lists and a pair apart. */
@experimental object Sorting:
  /** Puts numbers in order. */
  trait Sorter:
    /** The numbers given, least first. */
    def sort(numbers: List[BigInt]): List[BigInt]

  final class MergeSort extends Sorter:
    def sort(numbers: List[BigInt]): List[BigInt] =
      if numbers.length < 2 then numbers
      else
        val (left, right) = numbers.splitAt(numbers.length / 2)
        merge(sort(left), sort(right))

    /** Two lists in order, as one in order. */
    private def merge(left: List[BigInt], right: List[BigInt]): List[BigInt] = (left, right) match
      case (Nil, _)           => right
      case (_, Nil)           => left
      case (x :: xs, y :: ys) => if x <= y then x :: merge(xs, right) else y :: merge(left, ys)
