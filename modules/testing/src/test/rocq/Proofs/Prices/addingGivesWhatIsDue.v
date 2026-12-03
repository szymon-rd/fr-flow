Require Import FrFlowGen.Prices.addingGivesWhatIsDue.Spec.
Require Import Proofs.Prices.Lemmas.

Lemma addingGivesWhatIsDue_Proofs_impl : addingGivesWhatIsDue_Obl_impl.
Proof.
  unfold addingGivesWhatIsDue_Obl_impl, addingGivesWhatIsDue_claim. intros due add price tax dues adds _ _ _ s i.
  rewrite (Lemmas_due_is _ dues), (Lemmas_add_is _ adds). reflexivity.
Qed.
