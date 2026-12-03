Require Export FrFlowGen.Agree.Readings.
Require Export FrFlowGen.Agree.Code.
Require Import FrFlowGen.Agree.Code.Functions.
Require Import FrFlow.Rules.Sequential.

(** `ordered`: the three numbers ascend, or descend, or the first is the bias, or the first is the last. *)
Lemma Lemmas_ordered_runs :
  Computes.models Code_arith_ordered
    (fun state arguments => ((fst arguments < fst (snd arguments) /\ fst (snd arguments) <= fst (snd (snd arguments))) \/
       (fst arguments > fst (snd arguments) /\ fst (snd arguments) >= fst (snd (snd arguments))) \/ ~ fst arguments <> Arith_bias state \/
       fst arguments = fst (snd (snd arguments)), state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter.
  alone_run. repeat (alone_branch; alone_run).
  all: alone_end; eexists; (split; [reflexivity |]); cbn [fst snd Arith_bias]; (split; [| exact Hst]).
  all: apply read_prop_of; clear Hst Hr Hp.
  all: rewrite ?Z.gtb_ltb, ?Z.geb_leb, ?negb_true_iff, ?negb_false_iff in *.
  all: rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq, ?Z.eqb_neq in *.
  all: repeat match goal with E : context [(?x =? ?y)%Z] |- _ => destruct (Z.eqb_spec x y) end; try discriminate.
  all: intuition lia.
Qed.

Lemma Lemmas_Model_arith_ordered (ordered : Arith -> Z -> Z -> Z -> Prop) :
  Computes.computed Code_arith_ordered
    (fun state arguments => (ordered state (fst arguments) (fst (snd arguments)) (fst (snd (snd arguments))), state)) ->
  forall s x y z, ordered s x y z = ((x < y /\ y <= z) \/ (x > y /\ y >= z) \/ ~ x <> Arith_bias s \/ x = z).
Proof.
  intros H s x y z. exact (f_equal fst (computed_model _ _ _ Lemmas_ordered_runs H eq_refl s (x, (y, (z, tt))))).
Qed.
