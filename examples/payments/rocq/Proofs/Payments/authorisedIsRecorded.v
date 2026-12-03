Require Export FrFlowGen.Payments.authorisedIsRecorded.Spec.
Require Export Proofs.Payments.Lemmas.

(** A payment authorised is decided, and the answer is the decision recorded: it was decided already, or its
    decision was just put last. *)
Lemma authorisedIsRecorded_Proofs_impl : authorisedIsRecorded_Obl_impl.
Proof.
  unfold authorisedIsRecorded_Obl_impl, authorisedIsRecorded_claim.
  intros decided authorise approved decides authorises approves s p.
  rewrite !(Lemmas_Model_limits_decided _ decides), !(Lemmas_Model_limits_approved _ approves).
  destruct (Lemmas_authorise_cases _ authorises s p) as [[was e] | [wasnt (dec & hid & _ & _ & _ & _ & e)]];
    rewrite e; cbn [fst snd CardLimits_decisions].
  - split; [exact was | reflexivity].
  - split; [| reflexivity]. exists dec. split; [apply in_or_app; right; left; reflexivity | exact hid].
Qed.
