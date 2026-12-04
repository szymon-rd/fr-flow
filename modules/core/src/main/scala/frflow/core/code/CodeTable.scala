package frflow.core.code

import frflow.core.name.SymbolName

/** What defines each Definition apart from the nodes: at most one attachment per Definition (checked against every
  * statement mentioning it). The
  * members of a structure given a class (`unclaimed`) have their code whether or not a statement mentions them: an
  * example may call one no claim speaks of. A structure whose class holds another has a word for what it holds
  * (`held`: that word, and the words of the held structure's members): a claim that reaches a structure through
  * its holder is proven from the claims on what is held, not from the class given for it.
  */
final case class CodeTable(attached: Map[SymbolName, Attachment], unclaimed: Set[SymbolName] = Set.empty,
    held: Map[SymbolName, Set[SymbolName]] = Map.empty):
  /** The files of code read, each once: those of the words that are executions of it (`Code.Executing`), then
    * those of the members a method of it computes (`Code.Computed`), by name.
    */
  def read: List[ReadUnit] =
    val codes = attached.toList.sortBy(_._1.value).map(_._2.code)
    (codes.collect { case Code.Executing(us) => us }.flatten ++
      codes.collect { case Code.Computed(_, us, _, _) => us }.flatten.sortBy(_.name)).distinctBy(_.name)

  /** The names of the classes the files read define. */
  lazy val defined: List[String] =
    read.flatMap(_.tree.collect { case Datum.Of("ClassDef", Datum.Text(name) :: _) => name }).distinct

  /** Whether a word is an execution of the code read. */
  def executes: Boolean = attached.values.exists(_.code match
    case Code.Executing(_) => true
    case _                 => false)
