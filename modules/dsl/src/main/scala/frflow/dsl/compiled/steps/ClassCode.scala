package frflow.dsl.compiled.steps

import frflow.core.code.{Effect, Method}
import frflow.core.name.{SymbolName, TypeName}
import frflow.core.ty.Ty
import frflow.dsl.build.Source
import frflow.dsl.compiled.{Compiler, Known}
import frflow.dsl.compiled.source.{MemberName, ReadCode}
import frflow.dsl.lifted.{FrSpec, NotRead}
import frflow.dsl.lifted.steps.{OnJvm, StructureCode, StructureType}
import frflow.dsl.structure.{Lifted, StructureDeclaration, StructureMacros}
import frflow.dsl.term.RocqType
import frflow.dsl.vocab.Definition as Defined
import scala.quoted.Quotes

/** A class that implements a structure, read from its TASTy (`lifted[RecordedLimits]`). Its state is the record
  * of its constructor's fields; each member is its method of the code read. A class that holds structures is
  * given the word of each, in the order its constructor takes them: a call of a held structure's member is a
  * call of that word's, so the class is proven from the claims on the structures it is made with.
  */
object ClassCode:
  /** The class named, compiled: its words are those of the structures it holds. The files of its code are read
    * but those of the structures' traits, whose members' bodies are the classes'.
    */
  def of(q: Quotes, lifted: Lifted[?]): StructureCode[Any] =
    val (words, loader) = (lifted.words, lifted.cls.getClassLoader)
    val plain = Compiler(q, Known(Map.empty, Map.empty, Set.empty, loader))
    import plain.q.reflect.*
    val cls = Symbol.requiredClass(lifted.cls.getName.replace('$', '.'))
    val trt = implemented(plain)(cls)
    val held = holding(plain)(cls)
    given_(plain)(cls, held.map((f, s) => (f.name, s.name)), words)
    val traits = (trt :: held.map(_._2)).map(_.fullName).toSet
    val wiring = held.map(_._1.name).zip(words).toMap
    val state = record(Compiler(q, Known(Map.empty, Map.empty, traits, loader)))(cls, trt.name, lifted.cls)
    val members = Members(Steps(Compiler(q, Known(Map(trt.fullName -> state), wiring, traits, loader))), state)
    val (all, parts) = codes(members)(cls, trt, wiring)
    val onJvm = OnJvm(lifted.cls, trt.name, plain.stateFields(cls).map(_.name)).call
    new StructureCode[Any](cls.name, state, all, parts,
      StructureCode.Ran(ReadCode.reaching(lifted.cls, traits), methods(members)(cls, trt, wiring), onJvm))

  /** Of each member that changes the structure, its code among other calls, and what the class holds: of each
    * field given a word, that word's part of the class's state.
    */
  private def codes(members: Members)(implementing: Any, structure: Any,
      wiring: Map[String, StructureDeclaration[?]]): (Map[String, Defined[?]], List[StructureCode.Held]) =
    import members.steps.c.q.reflect.*
    val (cls, trt) = (implementing.asInstanceOf[Symbol], structure.asInstanceOf[Symbol])
    val all = StructureMacros.members(using members.steps.c.q)(trt.typeRef).flatMap((m, _, result) =>
      (try members.among(cls, m, result) catch case _: NotRead => None).map(StructureCode.among(m.name) -> _))
    val parts = wiring.toList.map((field, word) => StructureCode.Held(word.name, word.words,
      StructureDeclaration.held(members.state, word.name, word.rocqType),
      members.held(cls, cls.fieldMember(field))))
    (Map[String, Defined[?]](all*), parts)

  /** Each member's method as the code read names it, by the member's name: the class's method, or the field it
    * has the member as; with the members of the structures the class holds that it calls (`Called`).
    */
  private def methods(members: Members)(implementing: Any, structure: Any,
      wiring: Map[String, StructureDeclaration[?]]): Map[String, (Method, List[SymbolName])] =
    import members.steps.c.q.reflect.*
    val (cls, trt) = (implementing.asInstanceOf[Symbol], structure.asInstanceOf[Symbol])
    StructureMacros.members(using members.steps.c.q)(trt.typeRef).flatMap { (m, _, _) =>
      cls.declaredMethod(m.name).headOption.orElse(Option(cls.fieldMember(m.name)).filter(_.exists)).map { made =>
        val List(owner, name, signature) = MemberName.of(using members.steps.c.q)(made): @unchecked
        val effect = if m.flags.is(Flags.Mutable) then Effect.Changes else Effect.Asks
        m.name -> (Method(owner, name, signature, effect), Called.by(members.steps.c.q, wiring)(made))
      }
    }.toMap

  /** The record an object of a class that implements a structure has as a state of it: its constructor's fields,
    * an object among them that implements a structure the record of that object's own class.
    */
  def state(q: Quotes, made: Any): FrSpec[Any] =
    val loader = made.getClass.getClassLoader
    val plain = Compiler(q, Known(Map.empty, Map.empty, Set.empty, loader))
    import plain.q.reflect.*
    val cls = Symbol.requiredClass(made.getClass.getName.replace('$', '.'))
    val trt = implemented(plain)(cls)
    val held = holding(plain)(cls).map((f, structure) =>
      structure.fullName -> state(q, StructureType.read(made, f.name))).toMap
    record(Compiler(q, Known(held, Map.empty, held.keySet + trt.fullName, loader)))(cls, trt.name, made.getClass)

  /** The record the state of a class that implements a structure is: named as the structure, a field for each of
    * the class's constructor's, in order.
    */
  private def record(c: Compiler)(implementing: Any, name: String, made: Class[?]): FrSpec[Any] =
    import c.q.reflect.*
    val cls = implementing.asInstanceOf[Symbol]
    val fields = c.stateFields(cls)
    val names = fields.map(_.name)
    StructureType.record[Any]((name, cls.fullName, cls.pos.map(p => Source.relative(p.sourceFile.path))), made,
      fields.zipWithIndex.map { (f, i) =>
        val spec = c.spec(c.stateOfType(cls.typeRef.memberType(f), cls.tree), cls.tree)
        RocqType.Field[Any, Any](StructureType.selector[Any, Any]((f.name, i), (name, names), spec.ty), spec)
      })

  /** The fields of a class that hold structures, each with its structure, in the order the constructor takes
    * them.
    */
  private def holding(c: Compiler)(cls: c.q.reflect.Symbol): List[(c.q.reflect.Symbol, c.q.reflect.Symbol)] =
    c.stateFields(cls).flatMap(f => c.declarableOf(cls.typeRef.memberType(f)).map(f -> _))

  /** Refused unless `words` are one for each structure the class holds, each a word of its field's structure. */
  private def given_(c: Compiler)(cls: c.q.reflect.Symbol, held: List[(String, String)],
      words: List[StructureDeclaration[?]]): Unit =
    val asked = s"`lifted[${cls.name}](${held.map(_._1).mkString(", ")})`"
    if held.size != words.size then throw NotRead(s"FrFlow: ${cls.name} holds ${held.size} structures and is " +
      s"given ${words.size} words: give the word of each, in order ($asked)")
    held.zip(words).foreach { case ((field, structure), w) =>
      if w.rocqType.ty != Ty.Data(TypeName(structure)) then throw NotRead(s"FrFlow: ${cls.name} holds $field, a " +
        s"$structure, and is given ${w.name.value}, which is no word of that structure ($asked)")
    }

  /** The structure a class implements. */
  private def implemented(c: Compiler)(cls: c.q.reflect.Symbol): c.q.reflect.Symbol =
    c.declarableOf(cls.typeRef).filter(_ != cls).getOrElse(throw NotRead(s"FrFlow: ${cls.name} implements no " +
      "structure: a trait of the developer's whose members are over domain types"))
