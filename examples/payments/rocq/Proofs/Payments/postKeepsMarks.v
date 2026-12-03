Require Export FrFlowGen.Payments.postKeepsMarks.Spec.
Require Export Proofs.Payments.Lemmas.

(** Every payment with postings stays marked: `post` adds postings of the payment it marks alone. *)
Lemma postKeepsMarks_Proofs_impl : postKeepsMarks_Obl_impl.
Proof.
  unfold postKeepsMarks_Obl_impl, postKeepsMarks_claim.
  intros postingsOf posted post CpostingsOf Cposted Cpost s id_ p.
  rewrite !(Lemmas_Model_ledger_postingsOf _ CpostingsOf), !(Lemmas_Model_ledger_posted _ Cposted). intros H.
  destruct (Lemmas_post_cases _ Cpost s p) as [[was e] | [wasnt e]]; rewrite e; [exact H |].
  cbn [Ledger_postings Ledger_marked].
  destruct (classic (Payment_id_ p = id_)) as [same | other]; [right; left; exact same |].
  destruct H as [none | marked]; [left | right; right; exact marked].
  rewrite List_filter_app, none, !List_filter_cons, List_filter_nil. cbn [Posting_payment].
  rewrite !(ite_false _ _ _ other). reflexivity.
Qed.
