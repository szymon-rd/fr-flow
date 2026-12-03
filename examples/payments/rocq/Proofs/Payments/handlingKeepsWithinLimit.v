Require Export FrFlowGen.Payments.handlingKeepsWithinLimit.Spec.
Require Export Proofs.Payments.Lemmas.

(** Handling a payment keeps each card within its limit: of the card limits, `handle` only authorises. *)
Lemma handlingKeepsWithinLimit_Proofs_impl : handlingKeepsWithinLimit_Obl_impl.
Proof.
  unfold handlingKeepsWithinLimit_Obl_impl, handlingKeepsWithinLimit_claim.
  intros spent dailyLimit handle authorise Cspent Climit Chandle Cauth keeps h card day p.
  destruct Lemmas_post_computed as [post Cpost].
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_limits_held. cbn. apply keeps.
Qed.
