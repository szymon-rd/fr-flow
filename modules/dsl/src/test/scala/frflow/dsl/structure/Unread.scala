package frflow.dsl.structure

import language.experimental.captureChecking
import language.experimental.separationChecking
import caps.Mutable
import scala.annotation.experimental

/** Classes at the edge of what a define holds: a member with a loop, which is known by the code read alone, and
  * a field of a type the reader does not read.
  */
@experimental object Unread:
  /** A counter. */
  trait Counter extends Mutable:
    /** Counts up to a number: where it then stands. */
    update def upTo(n: BigInt): BigInt

  final class Looping(var at: BigInt) extends Counter:
    update def upTo(n: BigInt): BigInt =
      while at < n do at = at + BigInt(1)
      at

  /** A clock. */
  trait Clock:
    /** The time. */
    def now: BigInt

  final class Dated(val on: java.time.Instant) extends Clock:
    def now: BigInt = BigInt(on.getEpochSecond)
