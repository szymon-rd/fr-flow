Require Import FrFlowGen.Ringing.addingGivesWhatIsDue.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma addingGivesWhatIsDue_Proofs_impl : addingGivesWhatIsDue_Obl_impl.
Proof.
  unfold addingGivesWhatIsDue_Obl_impl, addingGivesWhatIsDue_claim.
  intros due add price tax pricing basket ring dues adds _ _ _ _ _ s i.
  rewrite (Lemmas_Model_basket_due _ dues), (Lemmas_Model_basket_add _ adds). reflexivity.
Qed.
