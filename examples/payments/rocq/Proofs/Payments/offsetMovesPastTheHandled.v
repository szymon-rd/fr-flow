Require Export FrFlowGen.Payments.offsetMovesPastTheHandled.Spec.
Require Export Proofs.Payments.Lemmas.

(** Handling the payment at the committed offset moves the offset one past: `handle` commits the payment's offset last. *)
Lemma offsetMovesPastTheHandled_Proofs_impl : offsetMovesPastTheHandled_Obl_impl.
Proof.
  unfold offsetMovesPastTheHandled_Obl_impl, offsetMovesPastTheHandled_claim.
  intros committed handle commit Ccommitted Chandle Ccommit moves h p.
  destruct Lemmas_authorise_computed as [authorise Cauth].
  destruct Lemmas_post_computed as [post Cpost].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_offsets_held. cbn. apply moves.
Qed.
