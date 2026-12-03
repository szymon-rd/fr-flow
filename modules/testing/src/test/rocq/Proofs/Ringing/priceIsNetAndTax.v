Require Import FrFlowGen.Ringing.priceIsNetAndTax.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma priceIsNetAndTax_Proofs_impl : priceIsNetAndTax_Obl_impl.
Proof.
  unfold priceIsNetAndTax_Obl_impl, priceIsNetAndTax_claim. intros price tax prices taxes s i.
  rewrite (Lemmas_price_is _ prices), (Lemmas_tax_is _ taxes). reflexivity.
Qed.
