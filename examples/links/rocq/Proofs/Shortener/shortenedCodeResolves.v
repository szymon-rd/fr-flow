Require Export FrFlowGen.Shortener.shortenedCodeResolves.Spec.
Require Export Proofs.Shortener.Lemmas.

(** The code a URL is given leads to it: a code given again led to it already, and a new code's link is put
    first. *)
Lemma shortenedCodeResolves_Proofs_impl : shortenedCodeResolves_Obl_impl.
Proof.
  unfold shortenedCodeResolves_Obl_impl, shortenedCodeResolves_claim.
  intros resolve shorten resolves shortens s u. rewrite (Lemmas_Model_shortener_resolve _ resolves).
  destruct (Lemmas_shorten_cases _ shortens s u) as [[l [_ [hl e]]] | [_ [k [_ e]]]]; rewrite e;
    cbn [fst snd Links_issued].
  - exact hl.
  - rewrite List_find_cons. cbn [Link_code]. rewrite ite_true by reflexivity. reflexivity.
Qed.
