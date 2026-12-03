Require Export FrFlowGen.Payments.eagerAppliesThePayment.Spec.
Require Export Proofs.Payments.Lemmas.

(** A payment the eager handler handled is decided, and posted if approved: run alone, it authorises and posts as the handler does, after committing. *)
Lemma eagerAppliesThePayment_Proofs_impl : eagerAppliesThePayment_Obl_impl.
Proof.
  unfold eagerAppliesThePayment_Obl_impl, eagerAppliesThePayment_claim.
  intros decided handle approved posted authorise post Cdecided Chandle Capproved Cposted Cauth Cpost recorded marked h p.
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_eager_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold commitFirstHandler_limits_held, commitFirstHandler_ledger_held. cbn.
  destruct (recorded (EagerHandler_limits h) p) as [dec e]. split; [exact dec |].
  destruct (classic (fst (authorise (EagerHandler_limits h) p))) as [yes | no].
  - right. rewrite (ite_true _ _ _ yes). apply marked.
  - left. intros yes. apply no. rewrite e. exact yes.
Qed.
