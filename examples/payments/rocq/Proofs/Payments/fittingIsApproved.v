Require Export FrFlowGen.Payments.fittingIsApproved.Spec.
Require Export Proofs.Payments.Lemmas.

(** A payment not decided that fits its card's limit is approved: `handle` answers what authorising it does. *)
Lemma fittingIsApproved_Proofs_impl : fittingIsApproved_Obl_impl.
Proof.
  unfold fittingIsApproved_Obl_impl, fittingIsApproved_claim.
  intros decided spent dailyLimit handle authorise Cdecided Cspent Climit Chandle Cauth fits h p.
  destruct Lemmas_post_computed as [post Cpost].
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_limits_held. cbn. apply fits.
Qed.
