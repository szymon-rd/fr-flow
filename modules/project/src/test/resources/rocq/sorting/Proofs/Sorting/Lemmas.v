Require Export FrFlowGen.Sorting.Readings.
Require Export FrFlowGen.Sorting.Code.
Require Import FrFlowGen.Sorting.Code.Functions.
Require Import FrFlow.Rules.Sequential.
Require Import Proofs.Sorting.Model Proofs.Sorting.Int32.

(** A call of the library that only computes: the code goes on with what it gives. *)
Lemma Lemmas_library {A : Type} t p (v : val) (k : outcome val -> Machine.P code obj A) (σ : state)
    (Q : A -> state -> Prop) :
  p = oret v -> total (Conforms.run Code_classes) t (k (Ok v)) σ Q ->
  total (Conforms.run Code_classes) t (pbind p k) σ Q.
Proof. intros -> H. exact H. Qed.

Lemma Lemmas_merge_cons x xs y ys :
  merge (x :: xs) (y :: ys) = if (x <=? y)%Z then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys.
Proof. reflexivity. Qed.

Lemma Lemmas_merge t (σ : state) on st (l r : list Z) :
  read r_Sorter (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "merge"
          "scala.collection.immutable.List,scala.collection.immutable.List:scala.collection.immutable.List"))
       (VList [on; VList (map vbig l); VList (map vbig r)])) σ
    (fun res σ' => res = inr (VList (map vbig (merge l r))) /\ σ' = σ).
Proof.
  intros Hs. pose proof Hs as Hst. read_ref Hs.
  revert r. induction l as [| x xs IHl]; intros r.
  - alone_enter Code_table Code_classes t Code_functions. alone_run Code_table. alone_end.
    split; [subst; destruct r; reflexivity | reflexivity].
  - induction r as [| y ys IHr].
    + alone_enter Code_table Code_classes t Code_functions. alone_run Code_table. alone_end.
      split; [subst; reflexivity | reflexivity].
    + cbn [map]. remember (map vbig xs) as vxs. remember (map vbig ys) as vys.
      alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
      alone_branch; alone_run Code_table.
      * subst vxs vys. alone_called (IHl (y :: ys)). intros res σ1 [-> ->].
        remember (map vbig (merge xs (y :: ys))) as merged. alone_run Code_table. alone_end.
        split; [| reflexivity]. subst merged. rewrite Lemmas_merge_cons, E. reflexivity.
      * subst vxs vys. alone_called IHr. intros res σ1 [-> ->].
        remember (map vbig (merge (x :: xs) ys)) as merged. alone_run Code_table. alone_end.
        split; [| reflexivity]. subst merged. rewrite Lemmas_merge_cons, E. reflexivity.
Qed.

Lemma Lemmas_sort t (σ : state) on st :
  read r_Sorter (s_obj σ) on = Some st ->
  forall n xs, (length xs <= n)%nat ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort"
          "scala.collection.immutable.List:scala.collection.immutable.List"))
       (VList [on; VList (map vbig xs)])) σ
    (fun res σ' => res = inr (VList (map vbig (sort_to n xs))) /\ σ' = σ).
Proof.
  intros Hs. pose proof Hs as Hst. read_ref Hs. induction n as [| n IH]; intros xs Hn.
  - remember (VList (map vbig xs)) as v. remember (length32 xs) as len.
    alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
    eapply (Lemmas_library _ _ (vint len)); [subst v len; cbn; rewrite length_map; reflexivity |].
    alone_run Code_table. alone_branch; alone_run Code_table.
    + alone_end. split; [subst v; reflexivity | reflexivity].
    + destruct xs; [| cbn in Hn; lia]. subst len. vm_compute in E. discriminate E.
  - remember (VList (map vbig xs)) as v. remember (length32 xs) as len.
    alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
    eapply (Lemmas_library _ _ (vint len)); [subst v len; cbn; rewrite length_map; reflexivity |].
    alone_run Code_table. alone_branch; alone_run Code_table.
    + alone_end. split; [subst v len; cbn [sort_to]; rewrite E; reflexivity | reflexivity].
    + eapply (Lemmas_library _ _ (vint len)); [subst v len; cbn; rewrite length_map; reflexivity |].
      alone_steps Code_table.
      eapply (Lemmas_library _ _ (int_of (Z.quot len 2))); [reflexivity |].
      alone_run Code_table.
      assert (1 <= half xs < length xs)%nat as Hhalf
        by (unfold half, length32; apply Int32_half; subst len; apply Z.ltb_ge in E; exact E).
      eapply (Lemmas_library _ _
        (pair (VList (map vbig (firstn (half xs) xs))) (VList (map vbig (skipn (half xs) xs)))));
        [subst v len; rewrite <- firstn_map, <- skipn_map; reflexivity |].
      remember (VList (map vbig (firstn (half xs) xs))) as vl.
      remember (VList (map vbig (skipn (half xs) xs))) as vr.
      alone_run Code_table.
      subst vl. alone_called (IH (firstn (half xs) xs)); [rewrite length_firstn; lia |].
      intros res σ1 [-> ->]. remember (VList (map vbig (sort_to n (firstn (half xs) xs)))) as sl.
      alone_run Code_table.
      subst vr. alone_called (IH (skipn (half xs) xs)); [rewrite length_skipn; lia |].
      intros res σ1 [-> ->]. remember (VList (map vbig (sort_to n (skipn (half xs) xs)))) as sr.
      alone_run Code_table.
      subst sl sr. alone_called Lemmas_merge; [exact Hst |]. intros res σ1 [-> ->].
      alone_run Code_table. alone_end.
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
  intros t σ on args st [xs []] (_ & Hs & Hargs). read_args Hargs.
  apply read_list_inv in Hv as (vs & -> & Hvs). apply Lemmas_numbers_read in Hvs. subst vs.
  eapply total_wand; [exact (Lemmas_sort t σ on st Hs (length xs) xs (le_n _)) |].
  intros r σ' [-> ->]. eexists. split; [reflexivity |].
  split; [apply read_list_of, Lemmas_numbers_made | exact Hs].
Qed.

Lemma Lemmas_Model_sorter_sort (sorter_sort : Sorter -> list Z -> list Z) :
  Computes.computed (Conforms.run Code_classes) r_Sorter (p_cons (r_list r_Z) p_nil) (r_list r_Z)
    (Member "frflow.project.rocq.samples.Sorting$.MergeSort" "sort"
       "scala.collection.immutable.List:scala.collection.immutable.List")
    (fun st a => (sorter_sort st (fst a), st)) ->
  forall s xs, sorter_sort s xs = sort xs.
Proof. intros H s xs. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_sort_runs H eq_refl s (xs, tt))). Qed.
