Require Export FrFlowGen.Payments.commitElsewhereChangesNothing.Spec.
Require Export Proofs.Payments.Lemmas.

(** Committing any other offset changes nothing: the comparison fails, and nothing is stored. *)
Lemma commitElsewhereChangesNothing_Proofs_impl : commitElsewhereChangesNothing_Obl_impl.
Proof.
  unfold commitElsewhereChangesNothing_Obl_impl, commitElsewhereChangesNothing_claim.
  intros committed commit reads commits o off elsewhere.
  rewrite (Lemmas_Model_offsets_committed _ reads) in elsewhere. rewrite (Lemmas_Model_offsets_commit _ commits). cbn [snd].
  exact (ite_false _ _ _ elsewhere).
Qed.
