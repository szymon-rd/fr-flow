package frflow.dsl.lifted.steps

import frflow.core.code.Method
import frflow.dsl.lifted.steps.StructureType.Held
import java.lang.reflect.{InvocationTargetException, Proxy}
import scala.collection.mutable

/** A member of a class that implements a structure, run by the class on the JVM among other calls a schedule
  * gives (`call.among(between)`, `call.steps`): each call the member makes of a structure the class holds is a
  * step, and before the k-th such call (the second is 2) the structure is as `between` says the others left it.
  * What evaluates an example about one interleaving; a claim about every interleaving (`amongOthers`) is proven
  * of the code read, not by this. `changing`: of each field that holds a structure, its members that change it.
  */
final class Scheduled(alone: OnJvm, changing: Map[String, Set[String]]):
  /** The method called on a state, a schedule and inputs: its result with the state after, and what was done
    * (`Call.Traces`: each step that changed a held structure, and what the others did before each call but the
    * first). A class that holds no structure takes one step: the call.
    */
  def call(method: Method)(given_ : List[Any]): Any =
    val (was, inputs) = (alone.held(given_.head), given_.drop(2))
    if changing.isEmpty then
      val did = alone.call(method)(was :: inputs).asInstanceOf[(Any, Any)]
      (did, (List((was, did._2)), Nil))
    else
      val run = Scheduled.Run(was, given_(1).asInstanceOf[Map[BigInt, Any]], changing)
      val gave = alone.invoke(method, run.self, inputs)
      ((gave, run.whole), (run.steps.toList, run.others.toList))

object Scheduled:
  /** One run: the class's object, each structure it holds behind a stand-in that counts the call, puts the
    * state the schedule gives before it, and passes it to the held object.
    */
  private final class Run(was: Held, between: Map[BigInt, Any], changing: Map[String, Set[String]]):
    val (steps, others) = (mutable.ListBuffer.empty[(Any, Any)], mutable.ListBuffer.empty[(Any, Any)])
    private val names = was.shape.names
    private val held = mutable.Map.from(names.zip(was.fields).collect { case (n, h: Held) => n -> OnJvm.made(h) })
    private var calls = 0
    val self: Any = OnJvm.constructed(was.shape.cls, names.zip(was.fields).map((n, v) =>
      if held.contains(n) then standIn(n) else v))

    /** The state the object is in: its own fields, and each held structure's as its object has it. */
    def whole: Held = Held(was.structure, names.zip(was.fields).map((n, v) =>
      held.get(n).fold(StructureType.read(self, n))(OnJvm.heldAs(v, _))))(was.shape)

    private def standIn(field: String): Any =
      val index = names.indexOf(field)
      val trt = OnJvm.constructor(was.shape.cls, names.size).getParameterTypes()(index)
      if !trt.isInterface then throw UnsupportedOperationException(s"${was.shape.cls.getName} holds $field by " +
        s"the class ${trt.getName}, not a trait: no schedule is run on it")
      Proxy.newProxyInstance(trt.getClassLoader, Array(trt), (_, called, args) =>
        calls += 1
        if calls >= 2 then interfered()
        val found = whole
        val gave = try called.invoke(held(field), Option(args).getOrElse(Array.empty[AnyRef])*)
          catch case e: InvocationTargetException => throw e.getCause
        if changing.get(field).exists(_(called.getName)) then steps += ((found, whole))
        gave)

    /** What the others did before this call: the state the schedule gives, put in the object's place. */
    private def interfered(): Unit =
      val before = whole
      val now = between.getOrElse(BigInt(calls), before).asInstanceOf[Held]
      others += ((before, now))
      if now != before then names.zip(now.fields).foreach {
        case (n, h: Held) if held.contains(n) => held(n) = OnJvm.made(h)
        case (n, value)                       => StructureType.write(self, n, value)
      }
