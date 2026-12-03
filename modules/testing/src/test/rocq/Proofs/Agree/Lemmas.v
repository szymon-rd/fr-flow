Require Export FrFlowGen.Agree.Readings.
Require Export FrFlowGen.Agree.Code.
Require Import FrFlowGen.Agree.Code.Functions.
Require Import FrFlow.Rules.Sequential.

(** `ordered`: the three numbers ascend, or descend, or the first is the bias, or the first is the last. *)
Lemma Lemmas_ordered_runs :
  Computes.models (Conforms.run Code_classes) r_Arith (p_cons r_Z (p_cons r_Z (p_cons r_Z p_nil))) r_prop
    (Member "frflow.eval.agree.Pure$.PlainArith" "ordered"
       "scala.math.BigInt,scala.math.BigInt,scala.math.BigInt:scala.Boolean")
    (fun s a => ((fst a < fst (snd a) /\ fst (snd a) <= fst (snd (snd a))) \/
       (fst a > fst (snd a) /\ fst (snd a) >= fst (snd (snd a))) \/ ~ fst a <> Arith_bias s \/
       fst a = fst (snd (snd a)), s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table. repeat (alone_branch; alone_run Code_table).
  all: alone_end; eexists; (split; [reflexivity |]); cbn [fst snd Arith_bias]; (split; [| exact Hst]).
  all: apply read_prop_of; clear Hst Hr Hp.
  all: rewrite ?Z.gtb_ltb, ?Z.geb_leb, ?negb_true_iff, ?negb_false_iff in *.
  all: rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq, ?Z.eqb_neq in *.
  all: repeat match goal with E : context [(?x =? ?y)%Z] |- _ => destruct (Z.eqb_spec x y) end; try discriminate.
  all: intuition lia.
Qed.

Lemma Lemmas_Model_arith_ordered (ordered : Arith -> Z -> Z -> Z -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_Arith (p_cons r_Z (p_cons r_Z (p_cons r_Z p_nil))) r_prop
    (Member "frflow.eval.agree.Pure$.PlainArith" "ordered"
       "scala.math.BigInt,scala.math.BigInt,scala.math.BigInt:scala.Boolean")
    (fun st a => (ordered st (fst a) (fst (snd a)) (fst (snd (snd a))), st)) ->
  forall s x y z, ordered s x y z = ((x < y /\ y <= z) \/ (x > y /\ y >= z) \/ ~ x <> Arith_bias s \/ x = z).
Proof.
  intros H s x y z. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_ordered_runs H eq_refl s (x, (y, (z, tt))))).
Qed.
