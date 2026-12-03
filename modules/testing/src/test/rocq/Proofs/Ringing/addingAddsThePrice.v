Require Import FrFlowGen.Ringing.addingAddsThePrice.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma addingAddsThePrice_Proofs_impl : addingAddsThePrice_Obl_impl.
Proof.
  unfold addingAddsThePrice_Obl_impl, addingAddsThePrice_claim. intros due add price dues adds prices s i.
  rewrite !(Lemmas_due_is _ dues), (Lemmas_add_is _ adds), !(Lemmas_price_is _ prices). split; reflexivity.
Qed.
