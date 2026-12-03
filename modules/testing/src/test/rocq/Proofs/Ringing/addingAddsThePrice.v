Require Import FrFlowGen.Ringing.addingAddsThePrice.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma addingAddsThePrice_Proofs_impl : addingAddsThePrice_Obl_impl.
Proof.
  unfold addingAddsThePrice_Obl_impl, addingAddsThePrice_claim. intros due add price dues adds prices s i.
  rewrite !(Lemmas_Model_basket_due _ dues), (Lemmas_Model_basket_add _ adds), !(Lemmas_Model_pricing_price _ prices). split; reflexivity.
Qed.
