Require Export FrFlowGen.Shortener.shortenKeepsExistingLinks.Spec.
Require Export Proofs.Shortener.Lemmas.

(** Shortening never changes where a code that leads somewhere leads: a code given again changes nothing, and a
    new code is none of the codes given, so none that leads anywhere. *)
Lemma shortenKeepsExistingLinks_Proofs_impl : shortenKeepsExistingLinks_Obl_impl.
Proof.
  unfold shortenKeepsExistingLinks_Obl_impl, shortenKeepsExistingLinks_claim.
  intros resolve shorten resolves shortens s u c defined.
  rewrite (Lemmas_Model_shortener_resolve _ resolves) in defined. rewrite !(Lemmas_Model_shortener_resolve _ resolves).
  destruct (Lemmas_shorten_cases _ shortens s u) as [[l [_ [_ e]]] | [_ [k [fresh e]]]]; rewrite e;
    cbn [snd Links_issued]; [reflexivity |].
  rewrite List_find_cons. cbn [Link_code]. destruct (classic (k = c)) as [h | h].
  - exfalso. destruct (Lemmas_resolve_some s c defined) as [l [i hc]].
    apply (fresh (Link_code l)); [| rewrite hc; exact h].
    apply in_or_app. left. apply in_map. exact i.
  - rewrite (ite_false _ _ _ h). reflexivity.
Qed.
