package frflow.dsl.lifted

import frflow.core.name.DefName
import frflow.dsl.build.{AsWritten, Site, WrittenAt}
import frflow.dsl.shape.{DefineShape, Elab}
import frflow.dsl.term.{RocqType, Term}
import frflow.dsl.vocab.Definition

/** A Definition FrFlow makes for the developer, as `define` makes one: named, its lambda a term over its input's,
  * its text the Scala as written. What a class holds in a field (`ClassCode`), and a type's contract.
  */
object Lifting:
  def one[A: FrSpec, R: FrSpec](name: DefName, at: WrittenAt, written: AsWritten)(body: Term[A] => Term[R])
      : Definition[A => R] = made(DefineShape.one[A, R])(name, written)(body).in(at)

  /** A type's contract (`FrSpec.where`): a define of the value's term. */
  def stated[A: RocqType](name: DefName, at: WrittenAt, written: AsWritten)(rule: Term[A] => Term[Boolean])
      : Definition[A => Boolean] = made(DefineShape.one[A, Boolean])(name, written)(rule).in(at)

  private def made[F](shape: DefineShape[F])(name: DefName, written: AsWritten)(body: shape.Lam): Definition[F] =
    shape.made(name, body, written.params,
      Elab.lambda(Site.Define(name), shape.types)(() => shape.body(body, written.params), written))
