Require Import FrFlowGen.Ringing.ringingAddsThePrice.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma ringingAddsThePrice_Proofs_impl : ringingAddsThePrice_Obl_impl.
Proof.
  unfold ringingAddsThePrice_Obl_impl, ringingAddsThePrice_claim. intros due ring price add dues rings prices _ _ s i.
  rewrite !(Lemmas_Model_basket_due _ dues), (Lemmas_Model_counter_ring _ rings), (Lemmas_Model_pricing_price _ prices). reflexivity.
Qed.
