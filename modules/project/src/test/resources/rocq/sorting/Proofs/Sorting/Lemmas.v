Require Export FrFlowGen.Sorting.Readings.
Require Export FrFlowGen.Sorting.Code.
Require Import FrFlowGen.Sorting.Code.Functions.
Require Import FrFlow.Rules.Sequential.
Require Import Proofs.Sorting.Model Proofs.Sorting.Int32.

Lemma Lemmas_merge_cons x xs y ys :
  merge (x :: xs) (y :: ys) = if (x <=? y)%Z then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys.
Proof. reflexivity. Qed.

(** `merge` gives what the model's `merge` gives, and changes nothing. *)
Lemma Lemmas_merge place (left right : list Z) :
  evaluates_to Code_run MergeSort.merge (vref MergeSort.class place)
    [VList (map vbig left); VList (map vbig right)] (VList (map vbig (merge left right))).
Proof.
  intros thread state. revert right. induction left as [| x xs IHleft]; intros right.
  - alone_enter. alone_run. alone_end. split; [subst; destruct right; reflexivity | reflexivity].
  - induction right as [| y ys IHright].
    + alone_enter. alone_run. alone_end. split; [subst; reflexivity | reflexivity].
    + cbn [map]. remember (map vbig xs) as vxs. remember (map vbig ys) as vys.
      alone_enter. alone_run. alone_branch; alone_run.
      * subst vxs vys. alone_called (IHleft (y :: ys)). intros outcome after [-> ->].
        remember (map vbig (merge xs (y :: ys))) as merged. alone_run. alone_end.
        split; [| reflexivity]. subst merged. rewrite Lemmas_merge_cons, E. reflexivity.
      * subst vxs vys. alone_called IHright. intros outcome after [-> ->].
        remember (map vbig (merge (x :: xs) ys)) as merged. alone_run. alone_end.
        split; [| reflexivity]. subst merged. rewrite Lemmas_merge_cons, E. reflexivity.
Qed.

(** `sort` gives what the model's `sort_to` gives at any depth the list's length is within. *)
Lemma Lemmas_sort place (depth : nat) (numbers : list Z) :
  (length numbers <= depth)%nat ->
  evaluates_to Code_run MergeSort.sort (vref MergeSort.class place)
    [VList (map vbig numbers)] (VList (map vbig (sort_to depth numbers))).
Proof.
  revert numbers. induction depth as [| depth IH]; intros numbers Hdepth thread state.
  - remember (VList (map vbig numbers)) as given. remember (length32 numbers) as len.
    alone_enter. alone_run.
    alone_library (vint len); [subst given len; cbn; rewrite length_map; reflexivity |].
    alone_run. alone_branch; alone_run.
    + alone_end. split; [subst given; reflexivity | reflexivity].
    + destruct numbers; [| cbn in Hdepth; lia]. subst len. vm_compute in E. discriminate E.
  - remember (VList (map vbig numbers)) as given. remember (length32 numbers) as len.
    alone_enter. alone_run.
    alone_library (vint len); [subst given len; cbn; rewrite length_map; reflexivity |].
    alone_run. alone_branch; alone_run.
    + alone_end. split; [subst given len; cbn [sort_to]; rewrite E; reflexivity | reflexivity].
    + alone_library (vint len); [subst given len; cbn; rewrite length_map; reflexivity |].
      alone_steps.
      alone_library (int_of (Z.quot len 2)); [reflexivity |].
      alone_run.
      assert (1 <= half numbers < length numbers)%nat as Hhalf
        by (unfold half, length32; apply Int32_half; subst len; apply Z.ltb_ge in E; exact E).
      alone_library
        (pair (VList (map vbig (firstn (half numbers) numbers))) (VList (map vbig (skipn (half numbers) numbers))));
        [subst given len; rewrite <- firstn_map, <- skipn_map; reflexivity |].
      remember (VList (map vbig (firstn (half numbers) numbers))) as vleft.
      remember (VList (map vbig (skipn (half numbers) numbers))) as vright.
      alone_run.
      subst vleft. alone_called (IH (firstn (half numbers) numbers)); [rewrite length_firstn; lia |].
      intros outcome after [-> ->].
      remember (VList (map vbig (sort_to depth (firstn (half numbers) numbers)))) as sleft.
      alone_run.
      subst vright. alone_called (IH (skipn (half numbers) numbers)); [rewrite length_skipn; lia |].
      intros outcome after [-> ->].
      remember (VList (map vbig (sort_to depth (skipn (half numbers) numbers)))) as sright.
      alone_run.
      subst sleft sright. alone_called Lemmas_merge. intros outcome after [-> ->].
      alone_run. alone_end.
      split; [| reflexivity]. subst len. cbn [sort_to]. rewrite E. reflexivity.
Qed.

Lemma Lemmas_numbers_read h vs xs : read_all r_Z h vs = Some xs -> vs = map vbig xs.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H; cbn [read_all] in H; [injection H as <-; reflexivity |].
  destruct (read r_Z h v) as [z |] eqn:E; [| discriminate].
  destruct (read_all r_Z h vs) as [zs |] eqn:Er; [| discriminate]. injection H as <-.
  apply read_Z_inv in E. subst v. rewrite (IH zs eq_refl). reflexivity.
Qed.

Lemma Lemmas_numbers_made h xs : read_all r_Z h (map vbig xs) = Some xs.
Proof. induction xs as [| x xs IH]; [reflexivity |]. cbn [map]. apply read_all_cons; [reflexivity | exact IH]. Qed.

(** `sort` computes the model's `sort`: every call ends, with what the function gives of the list given. *)
Lemma Lemmas_sort_runs :
  Computes.models (Conforms.run Code_classes) r_Sorter (p_cons (r_list r_Z) p_nil) (r_list r_Z)
    (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort"
       "scala.collection.immutable.List:scala.collection.immutable.List")
    (fun s a => (sort (fst a), s)).
Proof.
  intros thread state sorter arguments read_sorter [numbers []] (_ & Hsorter & Hgiven). read_args Hgiven.
  apply read_list_inv in Hv as (given & -> & Hnumbers). apply Lemmas_numbers_read in Hnumbers. subst given.
  pose proof Hsorter as Href. read_ref Href.
  eapply total_wand; [exact (Lemmas_sort _ (length numbers) numbers (le_n _) thread state) |].
  intros outcome after [-> ->]. eexists. split; [reflexivity |].
  split; [apply read_list_of, Lemmas_numbers_made | exact Hsorter].
Qed.

Lemma Lemmas_Model_sorter_sort (sorter_sort : Sorter -> list Z -> list Z) :
  Computes.computed (Conforms.run Code_classes) r_Sorter (p_cons (r_list r_Z) p_nil) (r_list r_Z)
    (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort"
       "scala.collection.immutable.List:scala.collection.immutable.List")
    (fun st a => (sorter_sort st (fst a), st)) ->
  forall s xs, sorter_sort s xs = sort xs.
Proof. intros H s xs. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_sort_runs H eq_refl s (xs, tt))). Qed.
