package frflow.proof.rocq

import frflow.core.ty.{DataType, Field}
import frflow.proof.layout.{Layout, Lowering}
import frflow.proof.prover.ast.*
import frflow.proof.prover.lower.LowerComputes
import frflow.proof.rocq.RocqNames.Scope
import frflow.proof.terms.{Computes, ReadAs}

/** How the values of the code read are read as a model's typed values (`FrFlow/Code/Reading.v`): for each domain
  * type the members a method of the code computes hold, take or give, its reading `r_<Type>`. A record is read of
  * an object of its class, each field read as its type's values, as the record made of them; an enum as
  * `EnumReadings` says. A structure's state is the record of the objects of the class given for it. A type is read
  * after those its fields are read as. Where an enum has a case that holds nothing, the readings speak of the
  * code's table: where the enum's module is.
  */
object ReadingsModule:
  def of(l: Lowering): Option[ProverModule] =
    val t = l.resolved.theory
    val read = Computes.all(t).flatMap(c => c.holds :: c.gives :: c.takes)
    val types = read.flatMap(ReadAs.data(t, _)).distinct.flatMap(t.vocabulary.dataType)
    val readings = types.map {
      case p: DataType.Product => record(l, p)
      case s: DataType.Sum     => EnumReadings.of(l, s)
    }
    val code = Option.when(types.exists { case s: DataType.Sum => EnumReadings.ofModule(s); case _ => false })(
      l.layout.code)
    Option.when(readings.nonEmpty)(ProverModule(l.layout.readings, l.layout.types :: code.toList ++ library,
      Preamble.generated, Names.path(l.kb.value), Nil, List(Decl.Rocq(readings.mkString("\n\n")))))

  /** The library's module of readings, named by its name. */
  private val library: List[ModuleName] = Layout.ofCode.filter(_.dotted.endsWith(".Reading"))

  private def typeName(d: DataType): String = RocqNames.identifier(Names.ident(d.typeName.value).text)
  private def tuple(xs: List[String]): String = xs.foldRight("tt")((x, rest) => s"($x, $rest)")

  /** An object of a class, each of the fields read as its type's values. */
  private[rocq] def obj(l: Lowering, cls: String, fields: List[Field]): String =
    val read = fields.foldRight("Reading.f_nil")((f, rest) => s"(Reading.f_cons ${RocqAnf.text(f.name)}%string " +
      s"${ReadAs.of(l.resolved.theory, f.ty).fold("")(text(l, _))} $rest)")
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

  /** A reading as Rocq's text of the term a statement names it by. */
  private def text(l: Lowering, r: ReadAs): String =
    RocqExpr(RocqNames.of(Nil))(LowerComputes[LExpr](l.kb, l.naming).reading(r))(using Scope(Nil, Nil, Set.empty))
