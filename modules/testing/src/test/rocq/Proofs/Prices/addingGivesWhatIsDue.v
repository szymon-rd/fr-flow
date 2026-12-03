Require Import FrFlowGen.Prices.addingGivesWhatIsDue.Spec.
Require Import Proofs.Prices.Lemmas.

Lemma addingGivesWhatIsDue_Proofs_impl : addingGivesWhatIsDue_Obl_impl.
Proof.
  unfold addingGivesWhatIsDue_Obl_impl, addingGivesWhatIsDue_claim. intros due add price tax dues adds _ _ _ s i.
  rewrite (Lemmas_Model_basket_due _ dues), (Lemmas_Model_basket_add _ adds). reflexivity.
Qed.
