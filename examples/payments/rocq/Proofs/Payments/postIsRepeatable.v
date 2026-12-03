Require Export FrFlowGen.Payments.postIsRepeatable.Spec.
Require Export Proofs.Payments.Lemmas.

(** Posting a payment again changes nothing: the first `post` left it marked, so the second leaves the ledger. *)
Lemma postIsRepeatable_Proofs_impl : postIsRepeatable_Obl_impl.
Proof.
  unfold postIsRepeatable_Obl_impl, postIsRepeatable_claim.
  intros post Cpost s p.
  destruct (Lemmas_post_cases _ Cpost (snd (post s p)) p) as [[_ e] | [unmarked _]]; [exact e | exfalso].
  apply unmarked. destruct (Lemmas_post_cases _ Cpost s p) as [[was e] | [wasnt e]]; rewrite e.
  - exact was.
  - left. reflexivity.
Qed.
