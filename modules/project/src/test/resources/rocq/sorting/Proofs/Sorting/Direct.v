Require Export FrFlowGen.Sorting.Readings.
Require Export FrFlowGen.Sorting.Code.
Require Import FrFlowGen.Sorting.Code.Functions.
Require Import FrFlow.Rules.Sequential.
Require Import Proofs.Sorting.Int32 Proofs.Sorting.Order.
From Stdlib Require Import List ZArith Lia Sorted.

(** The property, from the code alone: each function is gone through as it runs, and what is proven of each
    call is the property itself (what it gives is in order), not which function it computes. *)

(** A call of the library that only computes: the code goes on with what it gives. *)
Lemma Direct_library {A : Type} t p (v : val) (k : outcome val -> Machine.P code obj A) (σ : state)
    (Q : A -> state -> Prop) :
  p = oret v -> total (Conforms.run Code_classes) t (k (Ok v)) σ Q ->
  total (Conforms.run Code_classes) t (pbind p k) σ Q.
Proof. intros -> H. exact H. Qed.

(** `merge`, of two lists in order: it ends, with a list in order made of their numbers. *)
Lemma Direct_merge t (σ : state) on st (l r : list Z) :
  read r_Sorter (s_obj σ) on = Some st -> StronglySorted Z.le l -> StronglySorted Z.le r ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "merge"
          "scala.collection.immutable.List,scala.collection.immutable.List:scala.collection.immutable.List"))
       (VList [on; VList (map vbig l); VList (map vbig r)])) σ
    (fun res σ' =>
       exists ys, res = inr (VList (map vbig ys)) /\ StronglySorted Z.le ys /\
         (forall z, In z ys -> In z l \/ In z r) /\ σ' = σ).
Proof.
  intros Hs. pose proof Hs as Hst. read_ref Hs.
  revert r. induction l as [| x xs IHl]; intros r Hl Hr.
  - alone_enter Code_table Code_classes t Code_functions. alone_run Code_table. alone_end.
    exists r. subst. split; [destruct r; reflexivity |]. split; [exact Hr |]. split; [auto | reflexivity].
  - revert Hr. induction r as [| y ys IHr]; intros Hr.
    + alone_enter Code_table Code_classes t Code_functions. alone_run Code_table. alone_end.
      exists (x :: xs). subst. split; [reflexivity |]. split; [exact Hl |]. split; [auto | reflexivity].
    + pose proof Hl as Hl'. pose proof Hr as Hr'.
      apply StronglySorted_inv in Hl' as [Hxs Hx]. apply StronglySorted_inv in Hr' as [Hys Hy].
      cbn [map]. remember (map vbig xs) as vxs. remember (map vbig ys) as vys.
      alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
      alone_branch; alone_run Code_table.
      * subst vxs vys. alone_called (IHl (y :: ys)); [exact Hxs | exact Hr |].
        intros res σ1 (zs & -> & Hzs & Hin & ->). remember (map vbig zs) as merged.
        alone_run Code_table. alone_end. exists (x :: zs). subst merged. split; [reflexivity |].
        apply Z.leb_le in E. split; [| split; [| reflexivity]].
        -- constructor; [exact Hzs |]. apply Forall_forall. intros z Hz. destruct (Hin z Hz) as [H1 | [<- | H1]].
           ++ exact (proj1 (Forall_forall _ _) Hx z H1).
           ++ exact E.
           ++ pose proof (proj1 (Forall_forall _ _) Hy z H1). lia.
        -- intros z [<- | Hz]; [left; left; reflexivity |].
           destruct (Hin z Hz) as [H1 | H1]; [left; right; exact H1 | right; exact H1].
      * subst vxs vys. alone_called IHr; [exact Hys |].
        intros res σ1 (zs & -> & Hzs & Hin & ->). remember (map vbig zs) as merged.
        alone_run Code_table. alone_end. exists (y :: zs). subst merged. split; [reflexivity |].
        apply Z.leb_gt in E. split; [| split; [| reflexivity]].
        -- constructor; [exact Hzs |]. apply Forall_forall. intros z Hz. destruct (Hin z Hz) as [[<- | H1] | H1].
           ++ lia.
           ++ pose proof (proj1 (Forall_forall _ _) Hx z H1). lia.
           ++ exact (proj1 (Forall_forall _ _) Hy z H1).
        -- intros z [<- | Hz]; [right; left; reflexivity |].
           destruct (Hin z Hz) as [H1 | H1]; [left; exact H1 | right; right; exact H1].
Qed.

(** `sort`, of a list a 32-bit integer counts: it ends, with a list in order. *)
Lemma Direct_sort t (σ : state) on st :
  read r_Sorter (s_obj σ) on = Some st ->
  forall n xs, (length xs <= n)%nat -> (Z.of_nat (length xs) < 2147483648)%Z ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort"
          "scala.collection.immutable.List:scala.collection.immutable.List"))
       (VList [on; VList (map vbig xs)])) σ
    (fun res σ' => exists ys, res = inr (VList (map vbig ys)) /\ StronglySorted Z.le ys /\ σ' = σ).
Proof.
  intros Hs. pose proof Hs as Hst. read_ref Hs. induction n as [| n IH]; intros xs Hn Hb.
  - destruct xs; [| cbn [length] in Hn; lia].
    remember (VList (map vbig [])) as v. remember (wrap 32 (Z.of_nat (@length Z []))) as len.
    alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
    eapply (Direct_library _ _ (vint len)); [subst v len; reflexivity |].
    alone_run Code_table. alone_branch; alone_run Code_table.
    + alone_end. exists []. subst v. split; [reflexivity |]. split; [constructor | reflexivity].
    + subst len. vm_compute in E. discriminate E.
  - remember (VList (map vbig xs)) as v. remember (wrap 32 (Z.of_nat (length xs))) as len.
    alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
    eapply (Direct_library _ _ (vint len)); [subst v len; cbn; rewrite length_map; reflexivity |].
    alone_run Code_table. alone_branch; alone_run Code_table.
    + alone_end. exists xs. subst v. split; [reflexivity |]. split; [| reflexivity].
      subst len. rewrite Int32_small in E by lia. apply Z.ltb_lt in E.
      destruct xs as [| x [| y ys]]; [constructor | repeat constructor |]. cbn [length] in E. lia.
    + eapply (Direct_library _ _ (vint len)); [subst v len; cbn; rewrite length_map; reflexivity |].
      alone_steps Code_table.
      eapply (Direct_library _ _ (int_of (Z.quot len 2))); [reflexivity |].
      alone_run Code_table. remember (Z.to_nat (wrap 32 (Z.quot len 2))) as k.
      assert (1 <= k < length xs)%nat as Hk by (subst k len; apply Int32_half; apply Z.ltb_ge; exact E).
      eapply (Direct_library _ _ (pair (VList (map vbig (firstn k xs))) (VList (map vbig (skipn k xs)))));
        [subst v k; rewrite <- firstn_map, <- skipn_map; reflexivity |].
      remember (VList (map vbig (firstn k xs))) as vl. remember (VList (map vbig (skipn k xs))) as vr.
      alone_run Code_table.
      subst vl. alone_called (IH (firstn k xs)); [rewrite length_firstn; lia | rewrite length_firstn; lia |].
      intros res σ1 (ls & -> & Hls & ->). remember (VList (map vbig ls)) as sl. alone_run Code_table.
      subst vr. alone_called (IH (skipn k xs)); [rewrite length_skipn; lia | rewrite length_skipn; lia |].
      intros res σ1 (rs & -> & Hrs & ->). remember (VList (map vbig rs)) as sr. alone_run Code_table.
      subst sl sr. alone_called Direct_merge; [exact Hst | exact Hls | exact Hrs |].
      intros res σ1 (ys & -> & Hys & _ & ->). alone_run Code_table. alone_end.
      exists ys. subst. split; [reflexivity |]. split; [exact Hys | reflexivity].
Qed.

(** Every call of `sort` on a list a 32-bit integer counts ends, and an earlier place of what it gives holds
    no more than a later one. *)
Theorem Direct_sortedAscends t (σ : state) on st (xs : list Z) :
  read r_Sorter (s_obj σ) on = Some st -> (Z.of_nat (length xs) < 2147483648)%Z ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort"
          "scala.collection.immutable.List:scala.collection.immutable.List"))
       (VList [on; VList (map vbig xs)])) σ
    (fun res σ' =>
       exists ys, res = inr (VList (map vbig ys)) /\
         (forall i j, (i < j < length ys)%nat -> (nth i ys 0 <= nth j ys 0)%Z) /\ σ' = σ).
Proof.
  intros Hs Hb. eapply total_wand; [exact (Direct_sort t σ on st Hs (length xs) xs (le_n _) Hb) |].
  intros res σ' (ys & -> & Hys & ->). exists ys. split; [reflexivity |].
  split; [apply Order_nth; exact Hys | reflexivity].
Qed.
