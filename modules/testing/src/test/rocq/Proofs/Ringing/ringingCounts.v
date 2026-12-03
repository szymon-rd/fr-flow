Require Import FrFlowGen.Ringing.ringingCounts.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma ringingCounts_Proofs_impl : ringingCounts_Obl_impl.
Proof.
  unfold ringingCounts_Obl_impl, ringingCounts_claim. intros count ring due add counts rings dues _ _ s i.
  rewrite !(Lemmas_Model_counter_count _ counts), (Lemmas_Model_counter_ring _ rings), (Lemmas_Model_basket_due _ dues). split; reflexivity.
Qed.
