Require Export FrFlowGen.Payments.postAddsToNoPayment.Spec.
Require Export Proofs.Payments.Lemmas.

(** `post` adds no posting to a payment that is marked: it adds postings of an unmarked payment alone. *)
Lemma postAddsToNoPayment_Proofs_impl : postAddsToNoPayment_Obl_impl.
Proof.
  unfold postAddsToNoPayment_Obl_impl, postAddsToNoPayment_claim.
  intros postingsOf posted post CpostingsOf Cposted Cpost s id_ p.
  rewrite !(Lemmas_Model_ledger_postingsOf _ CpostingsOf), !(Lemmas_Model_ledger_posted _ Cposted).
  intros [none | marked]; [left; exact none | right].
  destruct (Lemmas_post_cases _ Cpost s p) as [[was e] | [wasnt e]]; rewrite e; [reflexivity |].
  cbn [Ledger_postings].
  assert (Payment_id_ p <> id_) as other by (intros same; apply wasnt; rewrite same; exact marked).
  rewrite List_filter_app, !List_filter_cons, List_filter_nil. cbn [Posting_payment].
  rewrite !(ite_false _ _ _ other). apply app_nil_r.
Qed.
