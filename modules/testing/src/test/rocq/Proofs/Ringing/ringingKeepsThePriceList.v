Require Import FrFlowGen.Ringing.ringingKeepsThePriceList.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma ringingKeepsThePriceList_Proofs_impl : ringingKeepsThePriceList_Obl_impl.
Proof.
  unfold ringingKeepsThePriceList_Obl_impl, ringingKeepsThePriceList_claim.
  intros price ring due add prices rings _ _ _ s i.
  rewrite !(Lemmas_Model_pricing_price _ prices), (Lemmas_Model_counter_ring _ rings). reflexivity.
Qed.
