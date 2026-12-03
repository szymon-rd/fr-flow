(* Written by hand in the form FrFlow generates for a model: the sample is no model, and `lifted[C]` does not
   read a class that takes lists apart yet. *)

Require Export FrFlowGen.Sorting.Code.
From Stdlib Require Import String.
Require FrFlow.Code.Reading.

(** What a sorter holds: nothing. *)
Record Sorter := Sorter_mk { }.

(** An object of the class MergeSort as a Sorter: it has no fields. *)
Definition r_Sorter : Reading.reading Sorter :=
  Reading.r_iso (Reading.r_object "frflow.project.rocq.samples.Sorting$.MergeSort"%string Reading.f_nil eq_refl)
    (fun 'tt => Sorter_mk)
    (fun x => tt)
    (fun x => match x with Sorter_mk => eq_refl end).
