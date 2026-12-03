package frflow.proof.prover.ast

/** How a generated theorem is proven: ` := rfl`; a term on the next line (` :=\n  Crm.N.Proofs.impl`); tactics
  * (` := by\n  frflow_auto`); or, of a statement of members the code read computes, each member first replaced
  * by the function a lemma of the developer's says the code computes (`lemmas`, in the order replaced), then as
  * `next`. Tactic lines are the AST's one text: FrFlow's own fixed tactics, never built from a model.
  */
enum Proof:
  case Rfl
  case Below(term: LExpr)
  case Tactics(lines: List[String])
  case Modelled(lemmas: List[ProverName], next: Proof)
