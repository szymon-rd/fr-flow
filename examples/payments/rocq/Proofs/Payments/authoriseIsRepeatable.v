Require Export FrFlowGen.Payments.authoriseIsRepeatable.Spec.
Require Export Proofs.Payments.Lemmas.

(** Authorising a payment again gives the answer it got and changes nothing: after the first call the payment is
    decided, so the second only answers. *)
Lemma authoriseIsRepeatable_Proofs_impl : authoriseIsRepeatable_Obl_impl.
Proof.
  unfold authoriseIsRepeatable_Obl_impl, authoriseIsRepeatable_claim.
  intros authorise authorises s p.
  destruct (Lemmas_authorise_cases _ authorises s p) as [[was e] | [wasnt (dec & hid & _ & _ & _ & _ & e)]];
    rewrite e; cbn [fst snd].
  - rewrite e. split; reflexivity.
  - destruct (Lemmas_authorise_cases _ authorises
      (CardLimits_mk (CardLimits_dailyLimit s) (CardLimits_decisions s ++ [dec])) p) as [[was2 e2] | [wasnt2 _]].
    + rewrite e2. split; reflexivity.
    + exfalso. apply wasnt2. exists dec. cbn [CardLimits_decisions].
      split; [apply in_or_app; right; left; reflexivity | exact hid].
Qed.
