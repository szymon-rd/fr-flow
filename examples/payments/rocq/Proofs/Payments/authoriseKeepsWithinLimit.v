Require Export FrFlowGen.Payments.authoriseKeepsWithinLimit.Spec.
Require Export Proofs.Payments.Lemmas.

(** Authorising a payment leaves a card within its limit of a day within it: a decision put last adds to what
    the card spent that day only when approved, and it is approved only when the sum stays within the limit. *)
Lemma authoriseKeepsWithinLimit_Proofs_impl : authoriseKeepsWithinLimit_Obl_impl.
Proof.
  unfold authoriseKeepsWithinLimit_Obl_impl, authoriseKeepsWithinLimit_claim.
  intros spent dailyLimit authorise spends limits authorises s card day p within.
  rewrite !(Lemmas_Model_limits_spent _ spends), !(Lemmas_Model_limits_dailyLimit _ limits) in *.
  destruct (Lemmas_authorise_cases _ authorises s p)
    as [[was e] | [wasnt (dec & hid & hcard & hday & hamount & fitting & e)]];
    rewrite e; cbn [snd CardLimits_decisions CardLimits_dailyLimit]; [exact within |].
  rewrite List_filter_app, List_foldl_app, List_filter_cons, List_filter_nil.
  destruct (classic (Decision_approved dec /\ Decision_card dec = card /\ Decision_day dec = day))
    as [counted | not].
  - rewrite (ite_true _ _ _ counted). rewrite List_foldl_cons, List_foldl_nil.
    destruct counted as (approved & c & d). apply fitting in approved.
    rewrite hcard in c. rewrite hday in d. subst card day. rewrite hamount. exact approved.
  - rewrite (ite_false _ _ _ not). rewrite List_foldl_nil. exact within.
Qed.
