package frflow.proof.obligation

import cats.data.NonEmptyList
import frflow.core.expr.Expr
import frflow.core.name.{DefName, NodeId, SymbolName}
import frflow.core.spec.Written
import frflow.core.ty.Ty

/** The statement of an obligation in the logic of refinement, before any syntax of a prover. Claims and conjuncts stand
  * applied to their open terms. `Forall` and `Exists` bind open terms in order: those of the claims of the nodes the
  * statement is `about`, then its conclusion's, then its hypotheses' (a statement binds the terms of what it is
  * about, not only of what it says); `ForEvery` and `ForSome` bind exactly the symbols named.
  */
enum Prop:
  case ClaimOf(node: NodeId, substitute: Map[SymbolName, Substitute])
  /** That every result a maker (a proven define) gives meets an `always[T]`:
    * `always.makes_<maker>` applied to the maker's code (`made_<maker>`).
    */
  case Makes(always: NodeId, maker: SymbolName, formula: Written[Expr], substitute: Map[SymbolName, Substitute])
  case ConjunctOf(node: NodeId, i: Int)
  /** A formula as written: its term, printed, with what stands for the Definitions given there (`code`: their proven
    * code); its IR, for the open terms it mentions.
    */
  case Formula(w: Written[Expr], code: Map[SymbolName, Substitute])
  case Implies(hyps: List[Hyp], conclusion: Prop)
  case Iff(left: Prop, right: Prop)
  case Both(props: NonEmptyList[Prop])
  case Not(p: Prop)
  case False
  case Forall(about: List[NodeId], body: Prop)
  case Exists(about: List[NodeId], body: Prop)
  /** `∀` these values, each provided where code runs. */
  case ForEvery(symbols: List[SymbolName], body: Prop)
  /** `∃` these values: the open ones a witness is asked for. */
  case ForSome(symbols: List[SymbolName], body: Prop)
  /** Some value of `ty` meets every rule given together: the `always[T]`s on it. */
  case Inhabited(rules: List[DefName], ty: Ty)
  /** A statement of the code read: where it binds one of these members of structures, it takes that the member is
    * what its method of the code computes (`terms.Computes`).
    */
  case OfCode(members: List[SymbolName], statement: Prop)
object Prop:
  def claim(n: NodeId): Prop = ClaimOf(n, Map.empty)
  /** `∀` the open terms of the claims of `about` and of `body`: every obligation's statement. */
  def over(about: List[NodeId], body: Prop): Prop = Forall(about, body)
