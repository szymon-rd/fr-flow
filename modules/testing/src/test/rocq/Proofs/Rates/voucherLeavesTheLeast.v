Require Import FrFlowGen.Rates.voucherLeavesTheLeast.Spec.
Require Import Proofs.Rates.Lemmas.

Lemma voucherLeavesTheLeast_Proofs_impl : voucherLeavesTheLeast_Obl_impl.
Proof.
  unfold voucherLeavesTheLeast_Obl_impl, voucherLeavesTheLeast_claim. intros least leasts s p.
  rewrite (Lemmas_least_is _ leasts). revert s p. frflow_auto.
Qed.
