Require Export FrFlowGen.Rates.Readings.
Require Export FrFlowGen.Rates.Code.
Require Import FrFlowGen.Rates.Code.Functions.
Require Import FrFlow.Rules.Sequential.

(** `least` is what the object holds as it. *)
Lemma Lemmas_least_runs :
  Computes.models (Conforms.run Code_classes) r_Rating p_nil r_Z
    (Member "frflow.eval.prices.Rates$.ListedRates" "least" "") (fun s a => (Rating_least s, s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field Code_table Code_classes t Code_functions.
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hst].
Qed.

Lemma Lemmas_least_is (least : Rating -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Rating p_nil r_Z
    (Member "frflow.eval.prices.Rates$.ListedRates" "least" "") (fun st a => (least st, st)) ->
  forall s, least s = Rating_least s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_least_runs H s tt)). Qed.
