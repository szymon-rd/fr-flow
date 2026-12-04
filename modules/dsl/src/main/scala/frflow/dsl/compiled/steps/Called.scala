package frflow.dsl.compiled.steps

import frflow.core.name.SymbolName
import frflow.dsl.structure.StructureDeclaration
import scala.quoted.Quotes

/** The members of the structures a class holds that a method of the class calls: in its body, or in a method of
  * the class that it calls. What a claim on the method is proven from, with the method's code: the claims on
  * those members.
  */
private[steps] object Called:
  /** `method`'s calls, in the order its code makes them, each once. `wiring`: the word of each structure the
    * class holds, by the field that holds it.
    */
  def by(q: Quotes, wiring: Map[String, StructureDeclaration[?]])(method: Any): List[SymbolName] =
    import q.reflect.*
    def within(m: Symbol, seen: Set[Symbol]): List[SymbolName] =
      val calls = new TreeAccumulator[List[SymbolName]]:
        def foldTree(found: List[SymbolName], tree: Tree)(owner: Symbol): List[SymbolName] = tree match
          case Select(on, member) if held(q, wiring)(on).exists(_.members.exists(_.name == member)) =>
            found ++ held(q, wiring)(on).map(_.member(member).name)
          case own: Ref if own.symbol.isDefDef && own.symbol.owner == m.owner && !seen(own.symbol)  =>
            foldOverTree(found ++ within(own.symbol, seen + own.symbol), tree)(owner)
          case other                                                                                =>
            foldOverTree(found, other)(owner)
      m.tree match
        case d: DefDef => d.rhs.fold(Nil)(calls.foldTree(Nil, _)(m))
        case _         => Nil
    val start = method.asInstanceOf[Symbol]
    within(start, Set(start)).distinct

  /** The word of the structure a call is made on: of a field of the class that holds one. */
  private def held(q: Quotes, wiring: Map[String, StructureDeclaration[?]])(on: Any)
      : Option[StructureDeclaration[?]] =
    import q.reflect.*
    on.asInstanceOf[Term] match
      case Select(This(_), field) => wiring.get(field)
      case Ident(field)           => wiring.get(field)
      case Typed(inner, _)        => held(q, wiring)(inner)
      case Inlined(_, Nil, inner) => held(q, wiring)(inner)
      case _                      => None
