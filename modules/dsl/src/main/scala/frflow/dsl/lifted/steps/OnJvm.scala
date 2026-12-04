package frflow.dsl.lifted.steps

import frflow.core.code.{Effect, Method}
import frflow.dsl.lifted.steps.StructureType.{Held, Shape}

/** A member of a class that implements a structure, run as the JVM runs it: an object of the class made from the
  * values of the state's fields, and the class's own method called on it. What evaluates a member in Scala
  * (`Code.Computed`): an example about it is judged by the class itself.
  */
final class OnJvm(cls: Class[?], structure: String, fields: List[String]):
  /** The method called on a state and inputs as Scala holds them: what the call gives; of a method that may
    * change its object, with the state after it. `structure` and `fields`: the state's record, as `StructureType`
    * names it.
    */
  def call(method: Method)(given_ : List[Any]): Any =
    val was = held(given_.head)
    val made = OnJvm.made(was)
    val gave = invoke(method, made, given_.tail)
    method.effect match
      case Effect.Asks    => gave
      case Effect.Changes => (gave, OnJvm.heldAs(was, made))

  /** A state as it is held: itself, or an object of the class taken apart. */
  def held(state: Any): Held = state match
    case held: Held => held
    case made       => Held(structure, fields.map(StructureType.read(made, _)))(Shape(cls, fields))

  /** The method called on an object of the class. */
  def invoke(method: Method, on: Any, inputs: List[Any]): Any =
    unwrapped(found(method.name, inputs.size).invoke(on, inputs.map(OnJvm.boxed)*))

  private def found(name: String, inputs: Int): java.lang.reflect.Method =
    val method = cls.getMethods.find(m => m.getName == name && m.getParameterCount == inputs).getOrElse(
      throw UnsupportedOperationException(s"${cls.getName} has no method $name of $inputs inputs"))
    method.setAccessible(true)
    method

  /** What the method threw is thrown as it was, not as reflection wraps it. */
  private def unwrapped(run: => Any): Any =
    try run
    catch case e: java.lang.reflect.InvocationTargetException => throw e.getCause

object OnJvm:
  /** An object in a state: of the state's class, its constructor given the fields' values, a structure it holds
    * an object made the same way. A value that is no state is itself.
    */
  def made(value: Any): Any = value match
    case held: Held => constructed(held.shape.cls, held.fields.map(made))
    case other      => other

  /** An object of `cls`, its constructor given `values`. */
  def constructed(cls: Class[?], values: List[Any]): Any = constructor(cls, values.size).newInstance(values.map(boxed)*)

  /** The constructor of `cls` that takes `inputs` values. */
  def constructor(cls: Class[?], inputs: Int): java.lang.reflect.Constructor[?] =
    val found = cls.getDeclaredConstructors.find(_.getParameterCount == inputs).getOrElse(
      throw UnsupportedOperationException(s"${cls.getName} has no constructor of $inputs inputs"))
    found.setAccessible(true)
    found

  /** The state an object is in, as `was` was held: its fields read, a structure it holds read the same way. */
  def heldAs(was: Any, made: Any): Any = was match
    case held: Held => Held(held.structure, held.shape.names.zip(held.fields).map((name, field) =>
        heldAs(field, StructureType.read(made, name))))(held.shape)
    case _          => made

  private def boxed(value: Any): AnyRef = value.asInstanceOf[AnyRef]
