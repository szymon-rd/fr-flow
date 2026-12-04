package frflow.testing

import frflow.*

/** The testing fixture: a shelf service picking the long enough books, its threshold provided where the code runs,
  * its code a define.
  */
object Shelf:
  final case class Book(title: String, pages: BigInt) derives RocqType

  enum Place derives RocqType:
    case Top, Bottom
    case Box(label: String, books: List[Book])

  val minPages = Declaration[BigInt]("the length readers asked for, from the settings")
  val picks = Declaration[(List[Book], BigInt) => List[Book]](
    "the books the shelf service picks from a shelf, asked for n")

  val pick = Node.claim("A call returns exactly the long enough books of the shelf.")(
    forall((shelf: Term[List[Book]], n: Term[BigInt]) =>
      picks(shelf, n).forall(b => shelf.contains(b) && b.pages >= minPages) &&
        shelf.forall(b => b.pages >= minPages implies picks(shelf, n).contains(b))))

  val longEnough = define { (shelf: Term[List[Book]], _: Term[BigInt]) => shelf.filter(b => b.pages >= minPages) }

  val kb: FrModel = FrModel("Shelf")(pick).defining(minPages.provided).defining(picks.define(longEnough))
