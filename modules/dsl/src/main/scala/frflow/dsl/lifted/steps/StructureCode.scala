package frflow.dsl.lifted.steps

import frflow.core.code.{Method, ReadUnit}
import frflow.core.name.SymbolName
import frflow.dsl.build.WrittenAt
import frflow.dsl.lifted.FrSpec
import frflow.dsl.vocab.Definition
import scala.annotation.publicInBinary

/** A class that implements a structure, read by FrFlow (`lifted[RecordedLimits]`): the record its state is, and
  * each member's code, a function of that record read from the method's body; of a member that changes the
  * structure, also its code among other calls (under `among(member)`). What a structure's word is given
  * (`limits.define(lifted[RecordedLimits])`), typed by the class; it is no word to mention in a statement. `held`
  * is each structure the class holds: the word given for it, and how a state of the class gives its state. `ran`
  * is the class as the code read from its TASTy has it. A member whose body no define holds has no code here: it
  * is known by its method of the code read alone.
  */
final class StructureCode[T] @publicInBinary private[dsl] (called: String, val state: FrSpec[T],
    val code: Map[String, Definition[?]], val held: List[StructureCode.Held], val ran: StructureCode.Ran)
    extends Definition[T](SymbolName(called), "", None, WrittenAt.none)(using state)

object StructureCode:
  /** The code a class's members are methods of: the files read (the class's, and those of the classes its code
    * names), each member's method as they name it, by the member's name, and a method called on the JVM
    * (`OnJvm`), on the state and the inputs as Scala holds them.
    */
  final case class Ran(units: List[ReadUnit], methods: Map[String, Method], onJvm: Method => List[Any] => Any)

  /** A structure a class holds: its word's name and its members' words, the word that is "what the class holds
    * as it" (`StructureDeclaration.held`), and that word's code, the class's field read.
    */
  final case class Held(part: SymbolName, members: List[SymbolName], word: Definition[?], code: Definition[?])

  /** What a member's code among other calls is kept under. */
  def among(member: String): String = s"$member among"
