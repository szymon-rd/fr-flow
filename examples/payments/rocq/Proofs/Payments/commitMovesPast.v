Require Export FrFlowGen.Payments.commitMovesPast.Spec.
Require Export Proofs.Payments.Lemmas.

(** Committing the committed offset moves it one past: the code compares the two and stores the next. *)
Lemma commitMovesPast_Proofs_impl : commitMovesPast_Obl_impl.
Proof.
  unfold commitMovesPast_Obl_impl, commitMovesPast_claim.
  intros committed commit reads commits o off at_.
  rewrite !(Lemmas_Model_offsets_committed _ reads) in *. rewrite (Lemmas_Model_offsets_commit _ commits). cbn [snd].
  rewrite (ite_true _ _ _ at_). reflexivity.
Qed.
