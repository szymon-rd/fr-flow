package frflow.proof.prover.lower

import cats.syntax.all.*
import frflow.core.code.Effect
import frflow.core.name.{KbName, TypeName}
import frflow.proof.prover.ast.{Binding, Names, ProverName, Syntax}
import frflow.proof.terms.{Computes, ReadAs}

/** That a member of a structure is what a method of the code read computes (`FrFlow/Code/Computes.v`):
  * `(Computes.computed (Conforms.run K.Code.classes) r_S (p_cons r_A … p_nil) r_R (Member owner name signature)
  * (fun st a => …))`, the last the member as the library takes one: from the state and the arguments, one pair
  * inside another, the result and the state after. A member that only asks leaves the state as it was. The
  * library's names are written with the module each is in, so that no name of the model is read as one.
  */
final class LowerComputes[E](kb: KbName, naming: Naming)(using syntax: Syntax[E]):
  private val atoms = new Atoms(syntax)
  import atoms.{call, const}

  def apply(c: Computes): E =
    val (st, a) = (Naming.helper("st", Set.empty), Naming.helper("a", Set.empty)).tupled.runA(naming).value
    val asked = call(syntax.name(Names.ident(c.member.value)), syntax.name(st) :: c.takes.indices.toList.map(i =>
      syntax.dot(List.fill(i)("2").foldLeft(syntax.name(a))(syntax.dot(_, _)), "1")))
    val gives = if c.method.effect == Effect.Changes then asked else syntax.tuple(List(asked, syntax.name(st)))
    call(const("FrFlow.Code.Computes.computed"), List(
      call(const("FrFlow.Code.Conforms.run"), List(syntax.const(Names.path(kb.value, "Code", "classes")))),
      reading(c.holds), c.takes.foldRight(const("FrFlow.Code.Computes.p_nil"))((r, rest) =>
        call(const("FrFlow.Code.Computes.p_cons"), List(reading(r), rest))), reading(c.gives),
      call(const("FrFlow.Scala.Tree.Member"), List(c.method.owner, c.method.name, c.method.signature).map(syntax.str)),
      syntax.paren(syntax.fun(List(Binding.Bare(st), Binding.Bare(a)), gives))))

  /** A reading, from the library's and the model's own of its domain types (`r_<Type>`). */
  def reading(r: ReadAs): E = r match
    case ReadAs.Number       => const("FrFlow.Code.Reading.r_Z")
    case ReadAs.Text         => const("FrFlow.Code.Reading.r_string")
    case ReadAs.Truth        => const("FrFlow.Code.Reading.r_prop")
    case ReadAs.Nothing      => const("FrFlow.Code.Reading.r_unit")
    case ReadAs.ListOf(a)    => call(const("FrFlow.Code.Reading.r_list"), List(reading(a)))
    case ReadAs.OptionOf(a)  => call(const("FrFlow.Code.Reading.r_option"), List(reading(a)))
    case ReadAs.PairOf(a, b) => call(const("FrFlow.Code.Reading.r_pair"), List(reading(a), reading(b)))
    case ReadAs.Data(n)      => syntax.const(List(LowerComputes.reading(n)))

object LowerComputes:
  /** The name of a domain type's reading, as the model's module of readings declares it. */
  def reading(n: TypeName): ProverName = Names.builtin("r_" + Names.ident(n.value).text)
