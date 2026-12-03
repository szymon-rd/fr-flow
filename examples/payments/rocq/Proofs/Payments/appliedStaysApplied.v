Require Export FrFlowGen.Payments.appliedStaysApplied.Spec.
Require Export Proofs.Payments.Lemmas.

(** A payment applied stays applied when another is handled: authorising keeps its decision, and posting keeps it posted. *)
Lemma appliedStaysApplied_Proofs_impl : appliedStaysApplied_Obl_impl.
Proof.
  unfold appliedStaysApplied_Obl_impl, appliedStaysApplied_claim.
  intros decided approved posted handle authorise post Cdecided Capproved Cposted Chandle Cauth Cpost keeps stays h id_ p.
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_limits_held, streamPaymentHandler_ledger_held. cbn.
  intros [dec applied]. destruct (keeps _ id_ p dec) as [dec' same]. split; [exact dec' |].
  rewrite same. destruct applied as [declined | was]; [left; exact declined | right].
  destruct (classic (fst (authorise (PaymentHandler_limits h) p))) as [yes | no].
  - rewrite (ite_true _ _ _ yes). apply stays. exact was.
  - rewrite (ite_false _ _ _ no). exact was.
Qed.
