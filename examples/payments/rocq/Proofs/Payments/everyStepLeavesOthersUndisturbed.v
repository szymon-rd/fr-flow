Require Export FrFlowGen.Payments.everyStepLeavesOthersUndisturbed.Spec.
Require Export Proofs.Payments.Lemmas.

(** Each step leaves every payment decided as it was, and posted if it was. `authorise` keeps the decisions
    made, `post` keeps what is posted, and `commit` changes neither the card limits nor the ledger; nothing is
    taken of the other callers. *)
Lemma everyStepLeavesOthersUndisturbed_Proofs_impl : everyStepLeavesOthersUndisturbed_Obl_impl.
Proof.
  unfold everyStepLeavesOthersUndisturbed_Obl_impl, everyStepLeavesOthersUndisturbed_claim.
  intros decided approved posted authorise post Cdecided Capproved Cposted Cauth Cpost keeps stays handler id p.
  destruct Lemmas_commit_computed as [commit Ccommit].
  eapply Computes.among_all_wand.
  - apply (Lemmas_handle_among authorise post commit (fun _ _ => True)
      (fun s s' =>
         (decided (streamPaymentHandler_limits_held s) id ->
          decided (streamPaymentHandler_limits_held s') id /\
          approved (streamPaymentHandler_limits_held s') id = approved (streamPaymentHandler_limits_held s) id) /\
         (posted (streamPaymentHandler_ledger_held s) id -> posted (streamPaymentHandler_ledger_held s') id))
      Cauth Cpost Ccommit handler p).
    unfold streamPaymentHandler_limits_held, streamPaymentHandler_ledger_held. cbv zeta. intros s1 _. cbn.
    split; [split; [apply keeps | auto] |]. split.
    + intros _ s2 _. split; [split; [auto | apply stays] |]. intros s3 _. auto.
    + intros _ s3 _. auto.
  - intros run H step Hin. exact (H (fun _ _ => I) step Hin).
Qed.
