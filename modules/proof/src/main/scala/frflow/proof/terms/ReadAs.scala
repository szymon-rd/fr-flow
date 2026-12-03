package frflow.proof.terms

import cats.syntax.all.*
import frflow.core.name.TypeName
import frflow.core.ty.{DataType, NumKind, Ty}
import frflow.core.vocab.Vocabulary

/** How a value of the machine the code read runs on is read as a typed value (`FrFlow/Code/Reading.v`): a number
  * of any size, a text, a truth value, nothing; a list, an option, a pair of what is read; a value of a domain
  * type: a record, an object of its class read field by field; an enum, an object of the class of one of its
  * cases.
  */
enum ReadAs:
  case Number, Text, Truth, Nothing
  case ListOf(of: ReadAs)
  case OptionOf(of: ReadAs)
  case PairOf(first: ReadAs, second: ReadAs)
  case Data(name: TypeName)

object ReadAs:
  /** The reading of a type's values; none of a type with a value the library has no reading of yet: an enum with
    * a case that holds nothing, a number of a fixed size, a map, a set, an either, a tuple of more than two, a
    * function, an opaque type.
    */
  def of(v: Vocabulary, ty: Ty): Option[ReadAs] = within(v, Set.empty)(ty)

  private def within(v: Vocabulary, inside: Set[TypeName])(ty: Ty): Option[ReadAs] = ty match
    case Ty.Bool                  => Some(Truth)
    case Ty.Str                   => Some(Text)
    case Ty.Unit                  => Some(Nothing)
    case Ty.Num(NumKind.Big)      => Some(Number)
    case Ty.ListOf(a)             => within(v, inside)(a).map(ListOf(_))
    case Ty.OptionOf(a)           => within(v, inside)(a).map(OptionOf(_))
    case Ty.TupleOf(List(a, b))   => (within(v, inside)(a), within(v, inside)(b)).mapN(PairOf(_, _))
    case Ty.Data(n) if !inside(n) =>
      fields(v, n).filter(_.forall(f => within(v, inside + n)(f).nonEmpty)).as(Data(n))
    case _                        => None

  /** The types of what an object of a domain type holds: a record's fields; of an enum whose every case holds
    * something, its cases' fields. A case that holds nothing is one object, which its class does not tell.
    */
  private def fields(v: Vocabulary, n: TypeName): Option[List[Ty]] = v.dataType(n).collect {
    case DataType.Product(_, _, fs)                             => fs.map(_.ty)
    case DataType.Sum(_, _, cs) if cs.forall(_.fields.nonEmpty) => cs.toList.flatMap(_.fields.map(_.ty))
  }

  /** The domain types a reading reads, each after those its fields are read as, once. */
  def data(v: Vocabulary, r: ReadAs): List[TypeName] = r match
    case Number | Text | Truth | Nothing => Nil
    case ListOf(a)                       => data(v, a)
    case OptionOf(a)                     => data(v, a)
    case PairOf(a, b)                    => (data(v, a) ++ data(v, b)).distinct
    case Data(n)                         =>
      (fields(v, n).toList.flatten.flatMap(of(v, _)).flatMap(data(v, _)) :+ n).distinct
