Require Export FrFlowGen.Payments.authoriseKeepsDecisions.Spec.
Require Export Proofs.Payments.Lemmas.

(** Authorising a payment leaves every payment decided before decided as it was: a decision is only ever put
    last, and only of a payment that had none. *)
Lemma authoriseKeepsDecisions_Proofs_impl : authoriseKeepsDecisions_Obl_impl.
Proof.
  unfold authoriseKeepsDecisions_Obl_impl, authoriseKeepsDecisions_claim.
  intros decided authorise approved decides authorises approves s id p was.
  rewrite !(Lemmas_Model_limits_decided _ decides) in *. rewrite !(Lemmas_Model_limits_approved _ approves).
  destruct (Lemmas_authorise_cases _ authorises s p) as [[pwas e] | [wasnt (dec & hid & _ & _ & _ & _ & e)]];
    rewrite e; cbn [snd CardLimits_decisions].
  - split; [exact was | reflexivity].
  - destruct was as (d & i & hd). split.
    + exists d. split; [apply in_or_app; left; exact i | exact hd].
    + apply propositional_extensionality. split.
      * intros (x & ix & hx & ax). apply in_app_or in ix. destruct ix as [ix | [<- | []]].
        -- exists x. auto.
        -- exfalso. apply wasnt. exists d. split; [exact i | congruence].
      * intros (x & ix & hx). exists x. split; [apply in_or_app; left; exact ix | exact hx].
Qed.
