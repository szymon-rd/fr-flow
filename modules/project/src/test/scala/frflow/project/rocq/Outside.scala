package frflow.project.rocq

/** A trait that is not among the files the client programs are read from (`clients.Plain`): a call through it is
  * a call of a member declared outside the code, which the object called decides (`Prims.call_override`).
  */
trait Limited:
  def limit: BigInt
  def within(n: BigInt): Boolean
