(** The model: merge sort as Rocq functions, written by hand. Nothing is taken from it on trust:
    `Lemmas.Lemmas_sort_runs` proves that `sort` is what the code's `sort` computes. *)

From Stdlib Require Import List ZArith.
Require Import FrFlow.Scala.Value.
Import ListNotations.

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
