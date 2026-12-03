Require Import FrFlowGen.Sorting.sortedAscends.Spec.
Require Import Proofs.Sorting.Lemmas.
Require Import FrFlowGen.Sorting.Code.Functions.
Require Import FrFlow.Rules.Sequential.
From Stdlib Require Import List ZArith Lia Sorted.

(** In a list in order, no number is above a later one. *)
Lemma sortedAscends_pairwise (numbers : list Z) :
  StronglySorted Z.le numbers -> List_Pairwise (fun earlier later => (earlier <= later)%Z) numbers.
Proof. induction 1 as [| x xs Hsorted IH Hall]; constructor; assumption. Qed.

(** * From the model

    `Lemmas_Model_sorter_sort` says what the code computes is the function `sort`; the rest is about that
    function, and never mentions the code. *)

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
  - cbn [sort_to]. assert (length32 xs = Z.of_nat (length xs)) as El by (apply Lemmas_int32_small; lia).
    destruct (Z.ltb_spec (length32 xs) 2) as [Hlt | Hge].
    + rewrite El in Hlt. destruct xs as [| x [| y ys]]; [constructor | repeat constructor |].
      cbn [length] in Hlt. lia.
    + assert (1 <= half xs < length xs)%nat as Hhalf by (unfold half, length32; apply Lemmas_int32_half; exact Hge).
      apply sortedAscends_merge; apply IH; (rewrite length_firstn || rewrite length_skipn); lia.
Qed.

(** The claim, of every function the code read for `sort` computes. *)
Lemma sortedAscends_Proofs_impl : sortedAscends_Obl_impl.
Proof.
  unfold sortedAscends_Obl_impl, sortedAscends_claim. intros sorter_sort H sorter numbers Hcounted.
  rewrite (Lemmas_Model_sorter_sort _ H). apply sortedAscends_pairwise.
  apply sortedAscends_sort_to; [apply le_n | exact Hcounted].
Qed.

(** * From the code alone

    The same claim once more, with no function named: each method is gone through as it runs, and what is
    proven of each call is the property itself (what it gives is in order). *)

(** `merge`, of two lists in order: it gives a list in order made of their numbers, and changes nothing. *)
Lemma sortedAscends_direct_merge (sorter : object MergeSort.class) (left right : list Z) :
  StronglySorted Z.le left -> StronglySorted Z.le right ->
  evaluates Code_run MergeSort.merge sorter
    [VList (map vbig left); VList (map vbig right)]
    (fun value => exists merged, value = VList (map vbig merged) /\ StronglySorted Z.le merged /\
       forall z, In z merged -> In z left \/ In z right).
Proof.
  intros Hleft Hright thread state. revert right Hright.
  induction left as [| x xs IHleft]; intros right Hright.
  - alone_enter. alone_run. alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
    exists right. subst. split; [destruct right; reflexivity |]. split; [exact Hright | auto].
  - revert Hright. induction right as [| y ys IHright]; intros Hright.
    + alone_enter. alone_run. alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
      exists (x :: xs). subst. split; [reflexivity |]. split; [exact Hleft | auto].
    + pose proof Hleft as Hxs. pose proof Hright as Hys.
      apply StronglySorted_inv in Hxs as [Hxs Hx]. apply StronglySorted_inv in Hys as [Hys Hy].
      cbn [map]. remember (map vbig xs) as vxs. remember (map vbig ys) as vys.
      alone_enter. alone_run. alone_branch; alone_run.
      * subst vxs vys. alone_called (IHleft Hxs (y :: ys)); [exact Hright |].
        intros outcome after (value & -> & (zs & -> & Hzs & Hin) & ->). remember (map vbig zs) as merged.
        alone_run. alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
        exists (x :: zs). subst merged. split; [reflexivity |]. apply Z.leb_le in E. split.
        -- constructor; [exact Hzs |]. apply Forall_forall. intros z Hz. destruct (Hin z Hz) as [H1 | [<- | H1]].
           ++ exact (proj1 (Forall_forall _ _) Hx z H1).
           ++ exact E.
           ++ pose proof (proj1 (Forall_forall _ _) Hy z H1). lia.
        -- intros z [<- | Hz]; [left; left; reflexivity |].
           destruct (Hin z Hz) as [H1 | H1]; [left; right; exact H1 | right; exact H1].
      * subst vxs vys. alone_called IHright; [exact Hys |].
        intros outcome after (value & -> & (zs & -> & Hzs & Hin) & ->). remember (map vbig zs) as merged.
        alone_run. alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
        exists (y :: zs). subst merged. split; [reflexivity |]. apply Z.leb_gt in E. split.
        -- constructor; [exact Hzs |]. apply Forall_forall. intros z Hz. destruct (Hin z Hz) as [[<- | H1] | H1].
           ++ lia.
           ++ pose proof (proj1 (Forall_forall _ _) Hx z H1). lia.
           ++ exact (proj1 (Forall_forall _ _) Hy z H1).
        -- intros z [<- | Hz]; [right; left; reflexivity |].
           destruct (Hin z Hz) as [H1 | H1]; [left; exact H1 | right; right; exact H1].
Qed.

(** `sort`, of a list a 32-bit integer counts: it gives a list in order, and changes nothing. *)
Lemma sortedAscends_direct_sort (sorter : object MergeSort.class) (depth : nat) (numbers : list Z) :
  (length numbers <= depth)%nat -> (Z.of_nat (length numbers) < 2147483648)%Z ->
  evaluates Code_run MergeSort.sort sorter [VList (map vbig numbers)]
    (fun value => exists sorted, value = VList (map vbig sorted) /\ StronglySorted Z.le sorted).
Proof.
  revert numbers. induction depth as [| depth IH]; intros numbers Hdepth Hcounted thread state.
  - destruct numbers; [| cbn [length] in Hdepth; lia].
    remember (VList (map vbig [])) as given. remember (wrap 32 (Z.of_nat (@length Z []))) as len.
    alone_enter. alone_run.
    alone_library (vint len); [subst given len; reflexivity |].
    alone_run. alone_branch; alone_run.
    + alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
      exists []. subst given. split; [reflexivity | constructor].
    + subst len. vm_compute in E. discriminate E.
  - remember (VList (map vbig numbers)) as given. remember (wrap 32 (Z.of_nat (length numbers))) as len.
    alone_enter. alone_run.
    alone_library (vint len); [subst given len; cbn; rewrite length_map; reflexivity |].
    alone_run. alone_branch; alone_run.
    + alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
      exists numbers. subst given. split; [reflexivity |].
      subst len. rewrite Lemmas_int32_small in E by lia. apply Z.ltb_lt in E.
      destruct numbers as [| x [| y ys]]; [constructor | repeat constructor |]. cbn [length] in E. lia.
    + alone_library (vint len); [subst given len; cbn; rewrite length_map; reflexivity |].
      alone_steps.
      alone_library (int_of (Z.quot len 2)); [reflexivity |].
      alone_run. remember (Z.to_nat (wrap 32 (Z.quot len 2))) as half.
      assert (1 <= half < length numbers)%nat as Hhalf
        by (subst half len; apply Lemmas_int32_half; apply Z.ltb_ge; exact E).
      alone_library (pair (VList (map vbig (firstn half numbers))) (VList (map vbig (skipn half numbers))));
        [subst given half; rewrite <- firstn_map, <- skipn_map; reflexivity |].
      remember (VList (map vbig (firstn half numbers))) as vleft.
      remember (VList (map vbig (skipn half numbers))) as vright.
      alone_run.
      subst vleft. alone_called (IH (firstn half numbers)); [rewrite length_firstn; lia | rewrite length_firstn; lia |].
      intros outcome after (value & -> & (sleft & -> & Hsleft) & ->).
      remember (VList (map vbig sleft)) as gleft. alone_run.
      subst vright. alone_called (IH (skipn half numbers)); [rewrite length_skipn; lia | rewrite length_skipn; lia |].
      intros outcome after (value & -> & (sright & -> & Hsright) & ->).
      remember (VList (map vbig sright)) as gright. alone_run.
      subst gleft gright. alone_called (sortedAscends_direct_merge sorter sleft sright Hsleft Hsright).
      intros outcome after (value & -> & (merged & -> & Hmerged & _) & ->). alone_run. alone_end.
      eexists. split; [reflexivity |]. split; [| reflexivity]. exists merged. subst.
      split; [reflexivity | exact Hmerged].
Qed.

(** `sort` meets its contract: called on a list a 32-bit integer counts, it ends with a list in order. *)
Lemma sortedAscends_direct_meets :
  Computes.meets Code_sorter_sort
    (fun sorter arguments => (Z.of_nat (length (fst arguments)) < 2147483648)%Z)
    (fun sorter arguments sorted after => StronglySorted Z.le sorted).
Proof.
  intros thread state receiver arguments sorter [numbers []] (_ & Hsorter & Hgiven) Hcounted. read_args Hgiven.
  apply read_list_inv in Hv as (given & -> & Hnumbers). apply Lemmas_numbers_read in Hnumbers. subst given.
  pose proof Hsorter as Href. read_ref Href.
  eapply total_wand;
    [exact (sortedAscends_direct_sort (Object _ r) (length numbers) numbers (le_n _) Hcounted thread state) |].
  intros outcome after (value & -> & (sorted & -> & Hsorted) & ->). exists (VList (map vbig sorted)), sorted, sorter.
  split; [reflexivity |]. split; [| exact Hsorted].
  split; [apply read_list_of, Lemmas_numbers_made | exact Hsorter].
Qed.

(** The claim, of every function the code read for `sort` computes. *)
Theorem sortedAscends_direct : sortedAscends_Obl_impl.
Proof.
  unfold sortedAscends_Obl_impl, sortedAscends_claim. intros sorter_sort H sorter numbers Hcounted.
  apply sortedAscends_pairwise.
  exact (computed_meets _ _ _ _ sortedAscends_direct_meets H eq_refl sorter (numbers, tt) Hcounted).
Qed.
