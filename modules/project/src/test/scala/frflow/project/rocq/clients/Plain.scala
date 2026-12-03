package frflow.project.rocq.clients

import frflow.project.rocq.Limited

/** Programs of one thread over values of the library and classes of their own: each answers a number, a digit
  * for each thing the code found. The JVM and the meaning in Rocq must give the same (`OxRunSuite`).
  */
object Plain:
  final case class Entry(id: String, amount: BigInt)

  enum Side:
    case Debit(of: String)
    case Credit(of: String)

  /** A limit held as a value: `Limited`, which declares it, is not among the files read. */
  final class Capped(val limit: BigInt) extends Limited:
    def within(n: BigInt): Boolean = n <= limit

  final class Book(var entries: List[Entry]):
    def add(e: Entry): Unit = if !entries.contains(e) then entries = e :: entries
    def total: BigInt = entries.foldLeft(BigInt(0))((sum, e) => sum + e.amount)
    def of(id: String): List[Entry] = entries.filter(e => e.id == id)

  private def digit(b: Boolean): Int = if b then 1 else 0

  /** A member a class holds as a value, and one it has a method for, called through the trait. */
  def heldMember(): Int =
    val l: Limited = Capped(BigInt(7))
    digit(l.limit == BigInt(7)) * 100 + digit(l.within(BigInt(7))) * 10 + digit(l.within(BigInt(8)))

  /** Numbers without bound: a product past what a `Long` holds is above a sum a `Long` holds, where one that
    * wrapped at 64 bits would be below it.
    */
  def bigNumbers(): Int =
    val most = BigInt(2147483647)
    val square = most * most
    val big = square * most
    digit(big > square + square) * 100 + digit(big - big == BigInt(0)) * 10 + digit(big + BigInt(1) <= big)

  /** A list an element is added to once, summed, filtered and searched: `contains` compares by `equals`. */
  def book(): Int =
    val b = Book(Nil)
    b.add(Entry("a", BigInt(1)))
    b.add(Entry("b", BigInt(2)))
    b.add(Entry("a", BigInt(1)))
    digit(b.total == BigInt(3)) * 100 + digit(b.of("a").length == 1) * 10 + digit(b.entries.exists(e => e.id == "c"))

  /** Two objects of a case class made apart are equal and are not one object; two cases of an enum differ. */
  def equalNotSame(): Int =
    val x = Entry("a", BigInt(1))
    val y = Entry("a", BigInt(1))
    digit(x == y) * 100 + digit(x eq y) * 10 + digit(Side.Debit("a") == Side.Credit("a"))

  /** The first element of a list a function accepts, or none. */
  def found(): Int =
    val es = List(Entry("a", BigInt(1)), Entry("b", BigInt(2)), Entry("b", BigInt(3)))
    es.find(e => e.id == "b") match
      case Some(e) => digit(e.amount == BigInt(2)) * 10 + digit(es.find(e => e.id == "c").isEmpty)
      case None    => 0

  private def sum(of: List[BigInt]): BigInt = of.foldLeft(BigInt(0))((a, b) => a + b)

  /** A list taken apart at a place: what is before it, what is from it, and both as a pair. A place before the
    * first element takes nothing, and one past the last takes all.
    */
  def parted(): Int =
    val xs = List(BigInt(1), BigInt(2), BigInt(3), BigInt(4), BigInt(5))
    val (before, from) = xs.splitAt(xs.length / 2)
    digit(sum(xs.take(2)) == BigInt(3) && xs.take(2).length == 2) * 10000 +
      digit(sum(xs.drop(2)) == BigInt(12) && xs.drop(2).length == 3) * 1000 +
      digit(sum(before) == BigInt(3) && sum(from) == BigInt(12)) * 100 +
      digit(xs.take(-1).isEmpty && xs.take(9).length == 5) * 10 +
      digit(xs.drop(-1).length == 5 && xs.drop(9).isEmpty)
