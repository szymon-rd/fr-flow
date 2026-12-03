Require Import Proofs.Sorting.Lemmas.
Require Import FrFlow.Rules.Sequential.
Require Import Proofs.Sorting.Model Proofs.Sorting.Int32 Proofs.Sorting.Order.
From Stdlib Require Import List ZArith Lia Sorted.

(** The property, from the model: `Lemmas_Model_sorter_sort` says what the code computes is the function
    `sort`; the rest is about that function, and never mentions the code. *)

(** What a merge holds comes from one of the two lists. *)
Lemma sortedAscends_merge_in (l r : list Z) (z : Z) : In z (merge l r) -> In z l \/ In z r.
Proof.
  revert r. induction l as [| x xs IHl]; intros r.
  - destruct r; intros H; right; exact H.
  - induction r as [| y ys IHr]; [intros H; left; exact H |].
    rewrite Lemmas_merge_cons. destruct (x <=? y)%Z.
    + intros [<- | H]; [left; left; reflexivity |].
      destruct (IHl _ H) as [H1 | H1]; [left; right; exact H1 | right; exact H1].
    + intros [<- | H]; [right; left; reflexivity |].
      destruct (IHr H) as [H1 | H1]; [left; exact H1 | right; right; exact H1].
Qed.

(** Two lists in order merge into one in order. *)
Lemma sortedAscends_merge (l r : list Z) :
  StronglySorted Z.le l -> StronglySorted Z.le r -> StronglySorted Z.le (merge l r).
Proof.
  revert r. induction l as [| x xs IHl]; intros r Hl Hr.
  - destruct r; exact Hr.
  - revert Hr. induction r as [| y ys IHr]; intros Hr; [exact Hl |].
    rewrite Lemmas_merge_cons. pose proof Hl as Hl'. pose proof Hr as Hr'.
    apply StronglySorted_inv in Hl' as [Hxs Hx]. apply StronglySorted_inv in Hr' as [Hys Hy].
    destruct (Z.leb_spec x y) as [Hxy | Hxy].
    + constructor; [apply IHl; assumption |]. apply Forall_forall. intros z Hz.
      apply sortedAscends_merge_in in Hz as [Hz | [<- | Hz]].
      * exact (proj1 (Forall_forall _ _) Hx z Hz).
      * exact Hxy.
      * pose proof (proj1 (Forall_forall _ _) Hy z Hz). lia.
    + constructor; [apply IHr; assumption |]. apply Forall_forall. intros z Hz.
      apply sortedAscends_merge_in in Hz as [[<- | Hz] | Hz].
      * lia.
      * pose proof (proj1 (Forall_forall _ _) Hx z Hz). lia.
      * exact (proj1 (Forall_forall _ _) Hy z Hz).
Qed.

(** A list a 32-bit integer counts, split as deep as it is long, comes out in order. *)
Lemma sortedAscends_sort_to (n : nat) :
  forall xs, (length xs <= n)%nat -> (Z.of_nat (length xs) < 2147483648)%Z -> StronglySorted Z.le (sort_to n xs).
Proof.
  induction n as [| n IH]; intros xs Hn Hb.
  - destruct xs; [constructor | cbn [length] in Hn; lia].
  - cbn [sort_to]. assert (length32 xs = Z.of_nat (length xs)) as El by (apply Int32_small; lia).
    destruct (Z.ltb_spec (length32 xs) 2) as [Hlt | Hge].
    + rewrite El in Hlt. destruct xs as [| x [| y ys]]; [constructor | repeat constructor |].
      cbn [length] in Hlt. lia.
    + assert (1 <= half xs < length xs)%nat as Hhalf by (unfold half, length32; apply Int32_half; exact Hge).
      apply sortedAscends_merge; apply IH; (rewrite length_firstn || rewrite length_skipn); lia.
Qed.

(** Every result of the code read for `sort` is in ascending order: of a list a 32-bit integer counts, an
    earlier place of what `sort` gives holds no more than a later one. *)
Theorem sortedAscends (sorter_sort : Sorter -> list Z -> list Z) :
  Computes.computed (Conforms.run Code_classes) r_Sorter (p_cons (r_list r_Z) p_nil) (r_list r_Z)
    (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort"
       "scala.collection.immutable.List:scala.collection.immutable.List")
    (fun st a => (sorter_sort st (fst a), st)) ->
  forall (sorter : Sorter) (xs : list Z) (i j : nat),
    (Z.of_nat (length xs) < 2147483648)%Z -> (i < j < length (sorter_sort sorter xs))%nat ->
    (nth i (sorter_sort sorter xs) 0 <= nth j (sorter_sort sorter xs) 0)%Z.
Proof.
  intros H sorter xs i j Hb Hij. rewrite (Lemmas_Model_sorter_sort _ H) in *.
  apply Order_nth; [| exact Hij]. apply sortedAscends_sort_to; [apply le_n | exact Hb].
Qed.
