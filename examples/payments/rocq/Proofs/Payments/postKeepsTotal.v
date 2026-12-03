Require Export FrFlowGen.Payments.postKeepsTotal.Spec.
Require Export Proofs.Payments.Lemmas.

(** Posting keeps the total: the two postings of a payment add up to nothing. *)
Lemma postKeepsTotal_Proofs_impl : postKeepsTotal_Obl_impl.
Proof.
  unfold postKeepsTotal_Obl_impl, postKeepsTotal_claim.
  intros total post Ctotal Cpost s p. rewrite !(Lemmas_Model_ledger_total _ Ctotal).
  destruct (Lemmas_post_cases _ Cpost s p) as [[was e] | [wasnt e]]; rewrite e; [reflexivity |].
  cbn [Ledger_postings]. rewrite List_foldl_app, !List_foldl_cons, List_foldl_nil. cbn [Posting_amount]. lia.
Qed.
