package frflow.dsl.structure

/** A class named to be read from the TASTy the compiler wrote for it (`lifted[RecordedLimits]`): what a
  * structure's word is defined by (`limits.define(lifted[RecordedLimits])`), and the code a model's execution is
  * of (`history.executing(lifted[Latch])`). `words` is the word of each structure the class holds, in the order
  * its constructor takes them. Nothing is read where it is written: the class is read as the model is built.
  */
final class Lifted[C] private[dsl] (val cls: Class[?], val words: List[StructureDeclaration[?]])
