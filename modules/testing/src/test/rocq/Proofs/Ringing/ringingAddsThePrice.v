Require Import FrFlowGen.Ringing.ringingAddsThePrice.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma ringingAddsThePrice_Proofs_impl : ringingAddsThePrice_Obl_impl.
Proof.
  unfold ringingAddsThePrice_Obl_impl, ringingAddsThePrice_claim. intros due ring price add dues rings prices _ _ s i.
  rewrite !(Lemmas_due_is _ dues), (Lemmas_ring_is _ rings), (Lemmas_price_is _ prices). reflexivity.
Qed.
