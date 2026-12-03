Require Import FrFlowGen.Agree.orderedOfOne.Spec.
Require Import Proofs.Agree.Lemmas.

Lemma orderedOfOne_Proofs_impl : orderedOfOne_Obl_impl.
Proof.
  unfold orderedOfOne_Obl_impl, orderedOfOne_claim. intros ordered ordereds s a.
  rewrite (Lemmas_ordered_is _ ordereds). right. right. right. reflexivity.
Qed.
