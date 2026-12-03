Require Export FrFlowGen.Payments.moneyIsConserved.Spec.
Require Export Proofs.Payments.Lemmas.

(** Handling a payment keeps the ledger's total: `handle` posts the payment or leaves the ledger. *)
Lemma moneyIsConserved_Proofs_impl : moneyIsConserved_Obl_impl.
Proof.
  unfold moneyIsConserved_Obl_impl, moneyIsConserved_claim.
  intros total handle post Ctotal Chandle Cpost keeps h p.
  destruct Lemmas_authorise_computed as [authorise Cauth].
  destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_ledger_held. cbn.
  destruct (classic (fst (authorise (PaymentHandler_limits h) p))) as [yes | no].
  - rewrite (ite_true _ _ _ yes). apply keeps.
  - rewrite (ite_false _ _ _ no). reflexivity.
Qed.
