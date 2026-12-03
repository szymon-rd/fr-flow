Require Export FrFlowGen.Payments.handlingKeepsMarks.Spec.
Require Export Proofs.Payments.Lemmas.

(** Handling a payment keeps every payment with postings marked: `handle` posts the payment or leaves the ledger. *)
Lemma handlingKeepsMarks_Proofs_impl : handlingKeepsMarks_Obl_impl.
Proof.
  unfold handlingKeepsMarks_Obl_impl, handlingKeepsMarks_claim.
  intros postingsOf posted handle post CpostingsOf Cposted Chandle Cpost keeps h id_ p.
  destruct Lemmas_authorise_computed as [authorise Cauth].
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_ledger_held. cbn.
  destruct (classic (fst (authorise (PaymentHandler_limits h) p))) as [yes | no].
  - rewrite (ite_true _ _ _ yes). apply keeps.
  - rewrite (ite_false _ _ _ no). intros H. exact H.
Qed.
