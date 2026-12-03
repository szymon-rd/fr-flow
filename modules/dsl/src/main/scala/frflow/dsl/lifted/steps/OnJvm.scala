package frflow.dsl.lifted.steps

import frflow.core.code.{Effect, Method}

/** A member of a class that implements a structure, run as the JVM runs it: an object of the class made from the
  * values of the state's fields, and the class's own method called on it. What evaluates in Scala a member no
  * define says (`Evaluated.ByClass`): an example about it is judged by the class itself.
  */
final class OnJvm(cls: Class[?], structure: String, fields: List[String]):
  /** The method called on a state and inputs as Scala holds them: what the call gives; of a method that may
    * change its object, with the state after it. `structure` and `fields`: the state's record, as `StructureType`
    * names it.
    */
  def call(method: Method)(given_ : List[Any]): Any =
    val made = make(StructureType.fieldsOf(given_.head, fields))
    val gave = unwrapped(found(method.name, given_.size - 1).invoke(made, given_.tail.map(boxed)*))
    method.effect match
      case Effect.Asks    => gave
      case Effect.Changes => (gave, StructureType.Held(structure, fields.map(StructureType.read(made, _))))

  /** An object of the class with these values of its constructor's fields. A class that holds a structure is not
    * made: the state of what it holds is no object of a class.
    */
  private def make(values: List[Any]): Any =
    if values.exists(_.isInstanceOf[StructureType.Held]) then
      throw UnsupportedOperationException(s"${cls.getName} holds a structure: no object of it is made from a state")
    val constructor = cls.getDeclaredConstructors.find(_.getParameterCount == values.size).getOrElse(
      throw UnsupportedOperationException(s"${cls.getName} has no constructor of ${values.size} inputs"))
    constructor.setAccessible(true)
    constructor.newInstance(values.map(boxed)*)

  private def found(name: String, inputs: Int): java.lang.reflect.Method =
    val method = cls.getMethods.find(m => m.getName == name && m.getParameterCount == inputs).getOrElse(
      throw UnsupportedOperationException(s"${cls.getName} has no method $name of $inputs inputs"))
    method.setAccessible(true)
    method

  private def boxed(value: Any): AnyRef = value.asInstanceOf[AnyRef]

  /** What the method threw is thrown as it was, not as reflection wraps it. */
  private def unwrapped(run: => Any): Any =
    try run
    catch case e: java.lang.reflect.InvocationTargetException => throw e.getCause
