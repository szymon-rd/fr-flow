Require Export FrFlowGen.Payments.noStepMakesMoney.Spec.
Require Export Proofs.Payments.Lemmas.

(** No step makes money. Of the three steps of `handle` only `post` changes the ledger, and it keeps the total;
    nothing is taken of the other callers. *)
Lemma noStepMakesMoney_Proofs_impl : noStepMakesMoney_Obl_impl.
Proof.
  unfold noStepMakesMoney_Obl_impl, noStepMakesMoney_claim.
  intros total post Ctotal Cpost keeps handler p.
  destruct Lemmas_authorise_computed as [authorise Cauth].
  destruct Lemmas_commit_computed as [commit Ccommit].
  eapply Computes.among_all_wand.
  - apply (Lemmas_handle_among authorise post commit (fun _ _ => True)
      (fun s s' => total (streamPaymentHandler_ledger_held s') = total (streamPaymentHandler_ledger_held s))
      Cauth Cpost Ccommit handler p).
    unfold streamPaymentHandler_ledger_held. cbv zeta. intros s1 _. cbn.
    split; [reflexivity |]. split.
    + intros _ s2 _. split; [apply keeps |]. intros s3 _. reflexivity.
    + intros _ s3 _. reflexivity.
  - intros run H step Hin. exact (H (fun _ _ => I) step Hin).
Qed.
