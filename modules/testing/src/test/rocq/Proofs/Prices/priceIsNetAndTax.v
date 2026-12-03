Require Import FrFlowGen.Prices.priceIsNetAndTax.Spec.
Require Import Proofs.Prices.Lemmas.

Lemma priceIsNetAndTax_Proofs_impl : priceIsNetAndTax_Obl_impl.
Proof.
  unfold priceIsNetAndTax_Obl_impl, priceIsNetAndTax_claim. intros price tax prices taxes s i.
  rewrite (Lemmas_Model_pricing_price _ prices), (Lemmas_Model_pricing_tax _ taxes). reflexivity.
Qed.
