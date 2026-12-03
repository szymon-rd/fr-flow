Require Import FrFlowGen.Ringing.ringingCounts.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma ringingCounts_Proofs_impl : ringingCounts_Obl_impl.
Proof.
  unfold ringingCounts_Obl_impl, ringingCounts_claim. intros count ring due add counts rings dues _ _ s i.
  rewrite !(Lemmas_count_is _ counts), (Lemmas_ring_is _ rings), (Lemmas_due_is _ dues). split; reflexivity.
Qed.
