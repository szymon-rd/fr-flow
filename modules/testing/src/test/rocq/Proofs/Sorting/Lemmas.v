Require Export FrFlowGen.Sorting.Readings.
Require Export FrFlowGen.Sorting.Code.
Require Import FrFlowGen.Sorting.Code.Functions.
Require Import FrFlow.Rules.Sequential.
From Stdlib Require Import List ZArith Lia.

(** The model: merge sort as Rocq functions, written by hand. Nothing is taken from it on trust:
    `Lemmas_sort_runs` proves that `sort` is what the code's `sort` computes, and no generated statement
    mentions it. *)

(** Two lists as one: the lesser head first. *)
Fixpoint merge (left : list Z) : list Z -> list Z :=
  fix into (right : list Z) : list Z :=
    match left, right with
    | [], _ => right
    | _, [] => left
    | x :: xs, y :: ys => if (x <=? y)%Z then x :: merge xs right else y :: into ys
    end.

(** A list's length as the JVM counts it: a 32-bit integer. *)
Definition length32 (xs : list Z) : Z := wrap 32 (Z.of_nat (length xs)).

(** Where a list is split: half its length, by 32-bit division. *)
Definition half (xs : list Z) : nat := Z.to_nat (wrap 32 (Z.quot (length32 xs) 2)).

(** Merge sort, at most `depth` splits deep. *)
Fixpoint sort_to (depth : nat) (xs : list Z) : list Z :=
  match depth with
  | O => xs
  | S d =>
      if (length32 xs <? 2)%Z then xs
      else merge (sort_to d (firstn (half xs) xs)) (sort_to d (skipn (half xs) xs))
  end.

(** Merge sort: a list is split fewer times deep than it is long. *)
Definition sort (xs : list Z) : list Z := sort_to (length xs) xs.

(** What is used of the JVM's 32-bit integers (`Value.wrap 32`). *)

(** A number a 32-bit integer holds is itself. *)
Lemma Lemmas_int32_small z : (0 <= z < 2147483648)%Z -> wrap 32 z = z.
Proof.
  intros H. unfold wrap. change (2 ^ 32)%Z with 4294967296%Z. change (2 ^ (32 - 1))%Z with 2147483648%Z.
  cbn zeta. rewrite Z.mod_small by lia. destruct (Z.ltb_spec z 2147483648); lia.
Qed.

Lemma Lemmas_int32_range z : (-2147483648 <= wrap 32 z < 2147483648)%Z.
Proof.
  unfold wrap. change (2 ^ 32)%Z with 4294967296%Z. change (2 ^ (32 - 1))%Z with 2147483648%Z. cbn zeta.
  pose proof (Z.mod_pos_bound z 4294967296 ltac:(lia)).
  destruct (Z.ltb_spec (z mod 4294967296) 2147483648); lia.
Qed.

(** A count that is positive as a 32-bit integer is no less than it. *)
Lemma Lemmas_int32_below z : (0 <= z)%Z -> (0 < wrap 32 z)%Z -> (wrap 32 z <= z)%Z.
Proof.
  intros H. unfold wrap. change (2 ^ 32)%Z with 4294967296%Z. change (2 ^ (32 - 1))%Z with 2147483648%Z. cbn zeta.
  pose proof (Z.mod_pos_bound z 4294967296 ltac:(lia)). pose proof (Z.mod_le z 4294967296 H ltac:(lia)).
  destruct (Z.ltb_spec (z mod 4294967296) 2147483648); lia.
Qed.

(** Half of a count of two or more, by 32-bit division: at least one, and less than the count. *)
Lemma Lemmas_int32_half (n : nat) :
  (2 <= wrap 32 (Z.of_nat n))%Z ->
  (1 <= Z.to_nat (wrap 32 (Z.quot (wrap 32 (Z.of_nat n)) 2)) < n)%nat.
Proof.
  intros H. pose proof (Lemmas_int32_range (Z.of_nat n)). pose proof (Lemmas_int32_below (Z.of_nat n) ltac:(lia) ltac:(lia)).
  remember (wrap 32 (Z.of_nat n)) as len. rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod len 2 ltac:(lia)). pose proof (Z.mod_pos_bound len 2 ltac:(lia)).
  rewrite Lemmas_int32_small by lia. lia.
Qed.

Lemma Lemmas_merge_cons x xs y ys :
  merge (x :: xs) (y :: ys) = if (x <=? y)%Z then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys.
Proof. reflexivity. Qed.

(** `merge` gives what the model's `merge` gives, and changes nothing. *)
Lemma Lemmas_merge (sorter : object MergeSort.class) (left right : list Z) :
  evaluates_to Code_run MergeSort.merge sorter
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
Lemma Lemmas_sort (sorter : object MergeSort.class) (depth : nat) (numbers : list Z) :
  (length numbers <= depth)%nat ->
  evaluates_to Code_run MergeSort.sort sorter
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
        by (unfold half, length32; apply Lemmas_int32_half; subst len; apply Z.ltb_ge in E; exact E).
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
  Computes.models Code_sorter_sort (fun sorter '(numbers, tt) => (sort numbers, sorter)).
Proof.
  intros thread state receiver arguments sorter [numbers []] (_ & Hsorter & Hgiven). read_args Hgiven.
  apply read_list_inv in Hv as (given & -> & Hnumbers). apply Lemmas_numbers_read in Hnumbers. subst given.
  pose proof Hsorter as Href. read_ref Href.
  eapply total_wand; [exact (Lemmas_sort (Object _ r) (length numbers) numbers (le_n _) thread state) |].
  intros outcome after [-> ->]. eexists. split; [reflexivity |].
  split; [apply read_list_of, Lemmas_numbers_made | exact Hsorter].
Qed.

Lemma Lemmas_Model_sorter_sort (sorter_sort : Sorter -> list Z -> list Z) :
  Computes.computed Code_sorter_sort (fun st a => (sorter_sort st (fst a), st)) ->
  forall sorter numbers, sorter_sort sorter numbers = sort numbers.
Proof.
  intros H sorter numbers.
  exact (f_equal fst (computed_model _ _ _ Lemmas_sort_runs H eq_refl sorter (numbers, tt))).
Qed.
