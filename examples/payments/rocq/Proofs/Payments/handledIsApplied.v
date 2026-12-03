Require Export FrFlowGen.Payments.handledIsApplied.Spec.
Require Export Proofs.Payments.Lemmas.

(** A payment handled is decided, and posted if approved: `handle` authorises it, which records its decision, and posts it where the answer is yes. *)
Lemma handledIsApplied_Proofs_impl : handledIsApplied_Obl_impl.
Proof.
  unfold handledIsApplied_Obl_impl, handledIsApplied_claim.
  intros decided handle approved posted authorise post Cdecided Chandle Capproved Cposted Cauth Cpost recorded marked h p.
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_limits_held, streamPaymentHandler_ledger_held. cbn.
  destruct (recorded (PaymentHandler_limits h) p) as [dec e]. split; [exact dec |].
  destruct (classic (fst (authorise (PaymentHandler_limits h) p))) as [yes | no].
  - right. rewrite (ite_true _ _ _ yes). apply marked.
  - left. intros yes. apply no. rewrite e. exact yes.
Qed.
