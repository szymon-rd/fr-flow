Require Export FrFlowGen.Payments.postKeepsPosted.Spec.
Require Export Proofs.Payments.Lemmas.

(** A payment posted stays posted: `post` only adds to the marks. *)
Lemma postKeepsPosted_Proofs_impl : postKeepsPosted_Obl_impl.
Proof.
  unfold postKeepsPosted_Obl_impl, postKeepsPosted_claim.
  intros posted post Cposted Cpost s id_ p. rewrite !(Lemmas_Model_ledger_posted _ Cposted). intros marked.
  destruct (Lemmas_post_cases _ Cpost s p) as [[was e] | [wasnt e]]; rewrite e; [exact marked | right; exact marked].
Qed.
