Require Export FrFlowGen.Sorting.Readings.
Require Export FrFlowGen.Sorting.Code.
Require Import FrFlowGen.Sorting.Code.Functions.
Require Import FrFlow.Rules.Sequential.
Require Import Proofs.Sorting.Int32 Proofs.Sorting.Order.
From Stdlib Require Import List ZArith Lia Sorted.

(** The property, from the code alone: each function is gone through as it runs, and what is proven of each
    call is the property itself (what it gives is in order), not which function it computes. *)

(** `merge`, of two lists in order: it gives a list in order made of their numbers, and changes nothing. *)
Lemma Direct_merge place (left right : list Z) :
  StronglySorted Z.le left -> StronglySorted Z.le right ->
  evaluates Code_run MergeSort.merge (vref MergeSort.class place)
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
Lemma Direct_sort place (depth : nat) (numbers : list Z) :
  (length numbers <= depth)%nat -> (Z.of_nat (length numbers) < 2147483648)%Z ->
  evaluates Code_run MergeSort.sort (vref MergeSort.class place) [VList (map vbig numbers)]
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
      subst len. rewrite Int32_small in E by lia. apply Z.ltb_lt in E.
      destruct numbers as [| x [| y ys]]; [constructor | repeat constructor |]. cbn [length] in E. lia.
    + alone_library (vint len); [subst given len; cbn; rewrite length_map; reflexivity |].
      alone_steps.
      alone_library (int_of (Z.quot len 2)); [reflexivity |].
      alone_run. remember (Z.to_nat (wrap 32 (Z.quot len 2))) as half.
      assert (1 <= half < length numbers)%nat as Hhalf
        by (subst half len; apply Int32_half; apply Z.ltb_ge; exact E).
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
      subst gleft gright. alone_called (Direct_merge place sleft sright Hsleft Hsright).
      intros outcome after (value & -> & (merged & -> & Hmerged & _) & ->). alone_run. alone_end.
      eexists. split; [reflexivity |]. split; [| reflexivity]. exists merged. subst. split; [reflexivity | exact Hmerged].
Qed.

(** Every call of `sort` on a list a 32-bit integer counts ends, and an earlier place of what it gives holds
    no more than a later one. *)
Theorem Direct_sortedAscends place (numbers : list Z) :
  (Z.of_nat (length numbers) < 2147483648)%Z ->
  evaluates Code_run MergeSort.sort (vref MergeSort.class place) [VList (map vbig numbers)]
    (fun value => exists sorted, value = VList (map vbig sorted) /\
       forall i j, (i < j < length sorted)%nat -> (nth i sorted 0 <= nth j sorted 0)%Z).
Proof.
  intros Hcounted thread state.
  eapply total_wand; [exact (Direct_sort place (length numbers) numbers (le_n _) Hcounted thread state) |].
  intros outcome after (value & -> & (sorted & -> & Hsorted) & ->). eexists. split; [reflexivity |].
  split; [| reflexivity]. exists sorted. split; [reflexivity | apply Order_nth; exact Hsorted].
Qed.
