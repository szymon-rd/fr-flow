Require Export FrFlowGen.Payments.fittingIsAuthorised.Spec.
Require Export Proofs.Payments.Lemmas.

(** A payment not yet decided that fits its card's limit of the day is authorised: its decision is put last,
    approved because it fits. *)
Lemma fittingIsAuthorised_Proofs_impl : fittingIsAuthorised_Obl_impl.
Proof.
  unfold fittingIsAuthorised_Obl_impl, fittingIsAuthorised_claim.
  intros decided spent dailyLimit authorise decides spends limits authorises s p [undecided fits].
  rewrite (Lemmas_Model_limits_decided _ decides) in undecided.
  rewrite (Lemmas_Model_limits_spent _ spends), (Lemmas_Model_limits_dailyLimit _ limits) in fits.
  destruct (Lemmas_authorise_cases _ authorises s p) as [[was e] | [wasnt (dec & hid & _ & _ & _ & fitting & e)]];
    rewrite e; cbn [fst].
  - contradiction.
  - exists dec. split; [apply in_or_app; right; left; reflexivity |]. split; [exact hid |].
    apply fitting. exact fits.
Qed.
