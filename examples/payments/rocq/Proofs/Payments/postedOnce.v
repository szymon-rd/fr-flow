Require Export FrFlowGen.Payments.postedOnce.Spec.
Require Export Proofs.Payments.Lemmas.

(** Handling a payment adds no posting to a payment that is marked: `handle` posts the payment or leaves the ledger. *)
Lemma postedOnce_Proofs_impl : postedOnce_Obl_impl.
Proof.
  unfold postedOnce_Obl_impl, postedOnce_claim.
  intros postingsOf posted handle post CpostingsOf Cposted Chandle Cpost adds h id_ p.
  destruct Lemmas_authorise_computed as [authorise Cauth].
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_ledger_held. cbn.
  destruct (classic (fst (authorise (PaymentHandler_limits h) p))) as [yes | no].
  - rewrite (ite_true _ _ _ yes). apply adds.
  - rewrite (ite_false _ _ _ no). intros _. right. reflexivity.
Qed.
