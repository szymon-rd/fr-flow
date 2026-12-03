Require Export FrFlowGen.Payments.everyStepKeepsWithinLimit.Spec.
Require Export Proofs.Payments.Lemmas.

(** No step takes a card over its limit. Of the three steps of `handle` only `authorise` changes the card
    limits, and it keeps a card within its limit; nothing is taken of the other callers. *)
Lemma everyStepKeepsWithinLimit_Proofs_impl : everyStepKeepsWithinLimit_Obl_impl.
Proof.
  unfold everyStepKeepsWithinLimit_Obl_impl, everyStepKeepsWithinLimit_claim.
  intros spent dailyLimit authorise Cspent Climit Cauth keeps handler card day p.
  destruct Lemmas_post_computed as [post Cpost].
  destruct Lemmas_commit_computed as [commit Ccommit].
  eapply Computes.among_all_wand.
  - apply (Lemmas_handle_among authorise post commit (fun _ _ => True)
      (fun s s' =>
         spent (streamPaymentHandler_limits_held s) card day <= dailyLimit (streamPaymentHandler_limits_held s) ->
         spent (streamPaymentHandler_limits_held s') card day <= dailyLimit (streamPaymentHandler_limits_held s'))
      Cauth Cpost Ccommit handler p).
    unfold streamPaymentHandler_limits_held. cbv zeta. intros s1 _. cbn.
    split; [apply keeps |]. split.
    + intros _ s2 _. split; [exact (fun within => within) |]. intros s3 _ within. exact within.
    + intros _ s3 _ within. exact within.
  - intros run H step Hin. exact (H (fun _ _ => I) step Hin).
Qed.
