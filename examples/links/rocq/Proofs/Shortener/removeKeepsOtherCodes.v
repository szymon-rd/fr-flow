Require Export FrFlowGen.Shortener.removeKeepsOtherCodes.Spec.
Require Export Proofs.Shortener.Lemmas.

(** Removing a code changes where no other code leads: filtering out the links of one code leaves the first link
    of any other where it was. *)
Lemma removeKeepsOtherCodes_Proofs_impl : removeKeepsOtherCodes_Obl_impl.
Proof.
  unfold removeKeepsOtherCodes_Obl_impl, removeKeepsOtherCodes_claim.
  intros resolve remove resolves removes s c d cd.
  rewrite (Lemmas_Model_shortener_remove _ removes). rewrite !(Lemmas_Model_shortener_resolve _ resolves). cbn [snd Links_issued].
  rewrite (Lemmas_find_filter_other _ c d cd). reflexivity.
Qed.
