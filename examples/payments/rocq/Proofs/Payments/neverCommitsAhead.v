Require Export FrFlowGen.Payments.neverCommitsAhead.Spec.
Require Export Proofs.Payments.Lemmas.

(** No step moves the committed offset but one that leaves the payment applied. The offset moves at the last
    step alone. By then the payment was authorised, so it is decided; and, if approved, it was posted. The other
    callers moved in between, and each move left the payment decided as it was and posted if it was: what
    the claim takes of them, read at each of their moves. *)
Lemma neverCommitsAhead_Proofs_impl : neverCommitsAhead_Obl_impl.
Proof.
  unfold neverCommitsAhead_Obl_impl, neverCommitsAhead_claim.
  intros decided approved posted committed authorise post Cdecided Capproved Cposted Ccommitted Cauth Cpost
    recorded marks handler p.
  destruct Lemmas_commit_computed as [commit Ccommit].
  eapply Computes.among_all_wand.
  - apply (Lemmas_handle_among authorise post commit
      (fun s s' =>
         (decided (streamPaymentHandler_limits_held s) (Payment_id_ p) ->
          decided (streamPaymentHandler_limits_held s') (Payment_id_ p) /\
          approved (streamPaymentHandler_limits_held s') (Payment_id_ p) =
            approved (streamPaymentHandler_limits_held s) (Payment_id_ p)) /\
         (posted (streamPaymentHandler_ledger_held s) (Payment_id_ p) ->
          posted (streamPaymentHandler_ledger_held s') (Payment_id_ p)))
      (fun s s' =>
         committed (streamPaymentHandler_offsets_held s') = committed (streamPaymentHandler_offsets_held s) \/
         (decided (streamPaymentHandler_limits_held s') (Payment_id_ p) /\
          (~ approved (streamPaymentHandler_limits_held s') (Payment_id_ p) \/
           posted (streamPaymentHandler_ledger_held s') (Payment_id_ p))))
      Cauth Cpost Ccommit handler p).
    unfold streamPaymentHandler_limits_held, streamPaymentHandler_ledger_held, streamPaymentHandler_offsets_held.
    cbv zeta. intros s1 _. cbn.
    destruct (recorded (PaymentHandler_limits s1) p) as [Hdecided Hsame].
    change (id__of p) with (Payment_id_ p) in *.
    split; [left; reflexivity |]. split.
    + intros _ s2 [Hkept2 _]. destruct (Hkept2 Hdecided) as [Hdecided2 _].
      split; [left; reflexivity |]. intros s3 [Hkept3 Hposted3]. right.
      split; [exact (proj1 (Hkept3 Hdecided2)) |]. right. apply Hposted3. apply (marks _ p).
    + intros Hno s3 [Hkept3 _]. destruct (Hkept3 Hdecided) as [Hdecided3 Happroved3]. right.
      split; [exact Hdecided3 |]. left. rewrite Happroved3, <- Hsame. exact Hno.
  - intros run H. exact H.
Qed.
