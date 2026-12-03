package frflow.eval.run

import frflow.core.analysis.resolution.Resolve
import frflow.core.code.{Code, Evaluated, Impl, Values}
import frflow.core.example.Given
import frflow.core.expr.{Exprs, Lambda}
import frflow.core.name.{DefName, NodeId, SymbolName}
import frflow.core.spec.Written
import frflow.core.Theory
import frflow.core.ty.Ty
import frflow.core.vocab.SymbolType
import frflow.eval.{Fn, ScalaValue}
import frflow.eval.term.Semantics

/** The values code reads, made explicitly for the examples and the generated tests (there is no ambient scope): the
  * meaning of each Definition with one (its plain Scala, its proven code run by the evaluator, its fixed value), and
  * the values given (an example's, a test's drawn values, production's), which win. A `define` is run by the
  * evaluator wherever it is called: there is nothing to wire for it.
  */
final class Wiring(semantics: Semantics, t: Theory):

  def values(supplied: Values): Values =
    lazy val all: Values = Values(meanings(() => all)) ++ supplied
    all

  /** The values given (an example's, production's), each as Scala holds it, typed by its declaration. */
  def supplied(gs: List[Given]): Values = Values(gs.map(g => g.symbol -> held(g)).toMap)

  /** What a test of `node`'s Definition needs given that wiring does not make, as today's `needed`: what its
    * statement reads (itself or through its defines) and what its code calls; not its own Definition, nor one with a
    * meaning wiring makes.
    */
  def needed(node: NodeId): List[SymbolName] =
    val own = t.node(node).flatMap(_.statement.definition)
    val made = meanings(() => Values.none).keySet
    (Resolve.mentions(t, node).symbols ++ own.toList.flatMap(reads)).distinct.filterNot(s => own.contains(s) || made(s))

  /** Each Definition with a meaning wiring can make: plain code, its proven define run by `Semantics`, its value;
    * and each define plain code says it calls (`c.defineTestedCalling(define)`), run by `Semantics`, read as `env(d)`.
    */
  private def meanings(values: () => Values): Map[SymbolName, () => Any] =
    (calledDefines ++ t.code.attached.toList.flatMap((d, a) => runs(d, a.code).map(d -> _)))
      .map((d, impl) => d -> (() => impl.make(values()))).toMap

  private def calledDefines: List[(SymbolName, Impl)] = t.code.attached.values.toList.flatMap(_.code match
    case Code.Tested(_, calls) => calls
    case _                     => Nil).distinct.flatMap(s => t.vocabulary.define(DefName(s.value)).map(x =>
    s -> proven(x.written)))

  /** The code a Definition runs as: its plain code, its proven define, or its fixed value. */
  private def runs(d: SymbolName, code: Code): Option[Impl] = code match
    case Code.Valued(v) => typeOf(d).map(ty => Impl(0, _ => Fn.ref(semantics.literal(v, ty))))
    case Code.Provided | Code.Executing(_) | Code.Among(_, _) => None
    case Code.Computed(_, _, Evaluated.ByClass(call))         =>
      typeOf(d).collect { case Ty.FnOf(ins, _) => called(ins.size, call) }
    case other          =>
      other.scala.map(_.impl).orElse(other.proven.flatMap(t.vocabulary.define).map(x => proven(x.written)))

  /** A member run by its class on the JVM, as a function of the state and the inputs. */
  private def called(arity: Int, call: List[Any] => Any): Impl =
    Impl(arity, _ => Fn.of[AnyRef](arity)(given_ => ScalaValue(call(given_.map(_.unwrap)))))

  private def held(g: Given): () => Any =
    val v = semantics.literal(g.value, typeOf(g.symbol).getOrElse(Ty.Unit)).unwrap
    () => v

  private def typeOf(d: SymbolName): Option[Ty] =
    t.vocabulary.symbol(d).map(_.ty).collect { case SymbolType.Typed(ty) => ty }

  private def proven(w: Written[Lambda]): Impl =
    val f = semantics.lambda(w)
    Impl(w.value.arity, values => Fn.of[AnyRef](w.value.arity)(f.called(values)))

  /** What a Definition's code reads: the Definitions plain code calls, as attached; a define, what it mentions. */
  private def reads(op: SymbolName): List[SymbolName] = t.code.attached.get(op).map(_.code) match
    case Some(Code.Tested(_, calls)) => calls
    case Some(c)                     =>
      t.vocabulary.closure(c.proven.toList).flatMap(d => Exprs.mentions(d.lambda.body).symbols)
    case None                        => Nil
