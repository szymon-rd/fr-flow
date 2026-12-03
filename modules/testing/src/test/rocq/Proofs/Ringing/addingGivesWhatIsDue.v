Require Import FrFlowGen.Ringing.addingGivesWhatIsDue.Spec.
Require Import Proofs.Ringing.Lemmas.

Lemma addingGivesWhatIsDue_Proofs_impl : addingGivesWhatIsDue_Obl_impl.
Proof.
  unfold addingGivesWhatIsDue_Obl_impl, addingGivesWhatIsDue_claim.
  intros due add price tax pricing basket ring dues adds _ _ _ _ _ s i.
  rewrite (Lemmas_due_is _ dues), (Lemmas_add_is _ adds). reflexivity.
Qed.
