Require Export FrFlowGen.Payments.redeliveryChangesNothing.Spec.
Require Export Proofs.Payments.Lemmas.

(** Committing an offset twice is committing it once: where the first commit moved the offset past it, the second
    finds another offset and leaves it; where the first left it, so does the second. *)
Lemma redeliveryChangesNothing_Proofs_commit_twice
    (committed : ConsumerOffsets -> Z) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  (forall o off, committed o = off -> committed (snd (commit o off)) = off + 1) ->
  (forall o off, committed o <> off -> snd (commit o off) = o) ->
  forall o off, snd (commit (snd (commit o off)) off) = snd (commit o off).
Proof.
  intros moves leaves o off. destruct (classic (committed o = off)) as [e | e].
  - apply leaves. rewrite (moves o off e). lia.
  - rewrite (leaves o off e). exact (leaves o off e).
Qed.

(** A payment handled again changes nothing: `handle` authorises, posts where the answer is yes, and commits, and
    the card limits, the ledger and the offsets each say so of their own step done twice. *)
Lemma redeliveryChangesNothing_Proofs_impl : redeliveryChangesNothing_Obl_impl.
Proof.
  unfold redeliveryChangesNothing_Obl_impl, redeliveryChangesNothing_claim.
  intros handle authorise post committed commit Chandle Cauth Cpost Ccommitted Ccommit again posted_again moves leaves
    h p.
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  cbn [fst snd PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets].
  destruct (again (PaymentHandler_limits h) p) as [e1 e2]. rewrite e1, e2. split; [reflexivity |]. f_equal.
  - destruct (classic (fst (authorise (PaymentHandler_limits h) p))) as [yes | no].
    + rewrite !(ite_true _ _ _ yes). apply posted_again.
    + rewrite !(ite_false _ _ _ no). reflexivity.
  - apply (redeliveryChangesNothing_Proofs_commit_twice committed commit); assumption.
Qed.
