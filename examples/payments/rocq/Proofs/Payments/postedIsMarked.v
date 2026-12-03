Require Export FrFlowGen.Payments.postedIsMarked.Spec.
Require Export Proofs.Payments.Lemmas.

(** A payment posted is marked: it was marked already, or `post` marks it. *)
Lemma postedIsMarked_Proofs_impl : postedIsMarked_Obl_impl.
Proof.
  unfold postedIsMarked_Obl_impl, postedIsMarked_claim.
  intros posted post Cposted Cpost s p. rewrite (Lemmas_Model_ledger_posted _ Cposted).
  destruct (Lemmas_post_cases _ Cpost s p) as [[was e] | [wasnt e]]; rewrite e.
  - exact was.
  - left. reflexivity.
Qed.
