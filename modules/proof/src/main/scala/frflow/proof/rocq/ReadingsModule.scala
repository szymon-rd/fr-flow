package frflow.proof.rocq

import frflow.core.ty.{Ctor, DataType, Field}
import frflow.proof.layout.{Layout, Lowering}
import frflow.proof.prover.ast.*
import frflow.proof.prover.lower.LowerComputes
import frflow.proof.rocq.RocqNames.Scope
import frflow.proof.terms.{Computes, ReadAs}

/** How the values of the code read are read as a model's typed values (`FrFlow/Code/Reading.v`): for each domain
  * type the members a method of the code computes hold, take or give, its reading `r_<Type>`. A record is read of
  * an object of its class, each field read as its type's values, as the record made of them; an enum of an object
  * of the class of one of its cases, as that case. A structure's state is the record of the objects of the class
  * given for it. A type is read after those its fields are read as.
  */
object ReadingsModule:
  def of(l: Lowering): Option[ProverModule] =
    val v = l.resolved.theory.vocabulary
    val read = Computes.all(l.resolved.theory).flatMap(c => c.holds :: c.gives :: c.takes)
    val readings = read.flatMap(ReadAs.data(v, _)).distinct.flatMap(v.dataType).map {
      case p: DataType.Product => record(l, p)
      case s: DataType.Sum     => sum(l, s)
    }
    Option.when(readings.nonEmpty)(ProverModule(l.layout.readings, l.layout.types :: library, Preamble.generated,
      Names.path(l.kb.value), Nil, List(Decl.Rocq(readings.mkString("\n\n")))))

  /** The library's module of readings, named by its name. */
  private val library: List[ModuleName] = Layout.ofCode.filter(_.dotted.endsWith(".Reading"))

  private def typeName(d: DataType): String = RocqNames.identifier(Names.ident(d.typeName.value).text)
  private def tuple(xs: List[String]): String = xs.foldRight("tt")((x, rest) => s"($x, $rest)")

  /** An object of a class, each of the fields read as its type's values. */
  private def obj(l: Lowering, cls: String, fields: List[Field]): String =
    val read = fields.foldRight("Reading.f_nil")((f, rest) => s"(Reading.f_cons ${RocqAnf.text(f.name)}%string " +
      s"${ReadAs.of(l.resolved.theory.vocabulary, f.ty).fold("")(text(l, _))} $rest)")
    s"(Reading.r_object ${RocqAnf.text(cls)}%string $read eq_refl)"

  private def record(l: Lowering, p: DataType.Product): String =
    val name = typeName(p)
    val gets = p.fields.map(f => s"${name}_${RocqNames.identifier(Names.ident(f.name).text)}")
    val xs = p.fields.indices.toList.map(i => s"x${i + 1}")
    s"""(** An object of ${p.scalaName} as a $name: each of its fields read. *)
       |Definition ${RocqNames.identifier(LowerComputes.reading(p.name).text)} : Reading.reading $name :=
       |  Reading.r_iso ${obj(l, p.scalaName, p.fields)}
       |    (fun '${tuple(xs)} => ${(s"${name}_mk" :: xs).mkString(" ")})
       |    (fun x => ${tuple(gets.map(g => s"$g x"))})
       |    (fun x => match x with ${(s"${name}_mk" :: xs.map(_ => "_")).mkString(" ")} => eq_refl end).""".stripMargin

  /** An enum: an object of the class of one of its cases (`<Enum>$.<Case>`), read as the fields of that case. The
    * cases are told apart by their classes: one of the first, or one of those after it.
    */
  private def sum(l: Lowering, s: DataType.Sum): String =
    val classOf = (c: Ctor) => s"${s.scalaName}$$.${c.name.value}"
    val cases = s.cases.toList.zipWithIndex.map((c, i) => (RocqNames.constructor(s.name.value, c.name.value),
      c.fields.indices.toList.map(k => s"x${k + 1}"), classOf(c) -> obj(l, classOf(c), c.fields), i))
    def at(i: Int, t: String) = (0 until i).foldLeft(if i == cases.size - 1 then t else s"inl $t")((inner, _) =>
      if inner.startsWith("(") then s"inr $inner" else s"inr ($inner)")
    def arms(f: ((String, List[String], (String, String), Int)) => String) = cases.map(f).mkString(" | ")
    def made(c: (String, List[String], (String, String), Int)) = (c._1 :: c._2).mkString(" ")
    s"""(** A value of ${s.scalaName} as a ${typeName(s)}: an object of the class of one of its cases. *)
       |Definition ${RocqNames.identifier(LowerComputes.reading(s.name).text)} : Reading.reading ${typeName(s)} :=
       |  Reading.r_iso ${either(cases.map(_._3))}
       |    (fun x => match x with ${arms(c => s"${at(c._4, tuple(c._2))} => ${made(c)}")} end)
       |    (fun x => match x with ${arms(c => s"${made(c)} => ${at(c._4, tuple(c._2))}")} end)
       |    (fun x => match x with ${arms(c => s"${made(c.copy(_2 = c._2.map(_ => "_")))} => eq_refl")} end)."""
      .stripMargin

  /** One of the first class's objects, or one of the others': each a class and the reading of its objects. */
  private def either(objects: List[(String, String)]): String = objects match
    case (_, o) :: Nil    => o
    case (c, o) :: others => s"(Reading.r_either $o ${either(others)} ${apart(c, others.map(_._1))})"
    case Nil              => ""

  /** That an object of a class is none of those of the other classes, told by the classes' names. */
  private def apart(cls: String, others: List[String]): String =
    def two(c: String) =
      s"(Reading.objects_disjoint ${RocqAnf.text(cls)}%string _ _ ${RocqAnf.text(c)}%string _ _ eq_refl)"
    others match
      case c :: Nil  => two(c)
      case c :: more => s"(Reading.either_disjoint _ _ _ _ ${two(c)} ${apart(cls, more)})"
      case Nil       => ""

  /** A reading as Rocq's text of the term a statement names it by. */
  private def text(l: Lowering, r: ReadAs): String =
    RocqExpr(RocqNames.of(Nil))(LowerComputes[LExpr](l.kb, l.naming).reading(r))(using Scope(Nil, Nil, Set.empty))
