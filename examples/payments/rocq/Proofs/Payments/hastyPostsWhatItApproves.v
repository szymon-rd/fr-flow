Require Export FrFlowGen.Payments.hastyPostsWhatItApproves.Spec.
Require Export Proofs.Payments.Lemmas.

(** The hasty handler posts what it approves: run alone, it posts the payment where its own check says the payment fits. *)
Lemma hastyPostsWhatItApproves_Proofs_impl : hastyPostsWhatItApproves_Obl_impl.
Proof.
  unfold hastyPostsWhatItApproves_Obl_impl, hastyPostsWhatItApproves_claim.
  intros handle posted post Chandle Cposted Cpost marked h p.
  destruct Lemmas_spent_computed as [spent Cspent]. destruct Lemmas_dailyLimit_computed as [dailyLimit Climit].
  destruct Lemmas_authorise_computed as [authorise Cauth].
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_hasty_handle _ _ _ _ _ _ Chandle Cspent Climit Cauth Cpost Ccommit).
  unfold checkThenActHandler_ledger_held. cbn. intros fits. rewrite (ite_true _ _ _ fits). apply marked.
Qed.
