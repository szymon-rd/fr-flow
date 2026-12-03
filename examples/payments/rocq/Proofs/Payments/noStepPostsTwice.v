Require Export FrFlowGen.Payments.noStepPostsTwice.Spec.
Require Export Proofs.Payments.Lemmas.

(** No step adds to the postings of a payment that has some. Of the three steps of `handle` only `post` changes
    the ledger, and it adds to no payment that has postings and is marked; nothing is taken of the other
    callers. *)
Lemma noStepPostsTwice_Proofs_impl : noStepPostsTwice_Obl_impl.
Proof.
  unfold noStepPostsTwice_Obl_impl, noStepPostsTwice_claim.
  intros postingsOf posted post Cpostings Cposted Cpost adds handler id p.
  destruct Lemmas_authorise_computed as [authorise Cauth].
  destruct Lemmas_commit_computed as [commit Ccommit].
  eapply Computes.among_all_wand.
  - apply (Lemmas_handle_among authorise post commit (fun _ _ => True)
      (fun s s' =>
         postingsOf (streamPaymentHandler_ledger_held s) id = [] \/ posted (streamPaymentHandler_ledger_held s) id ->
         postingsOf (streamPaymentHandler_ledger_held s) id = [] \/
         postingsOf (streamPaymentHandler_ledger_held s') id = postingsOf (streamPaymentHandler_ledger_held s) id)
      Cauth Cpost Ccommit handler p).
    unfold streamPaymentHandler_ledger_held. cbv zeta. intros s1 _. cbn.
    split; [right; reflexivity |]. split.
    + intros _ s2 _. split; [apply adds |]. intros s3 _ _. right. reflexivity.
    + intros _ s3 _ _. right. reflexivity.
  - intros run H step Hin. exact (H (fun _ _ => I) step Hin).
Qed.
