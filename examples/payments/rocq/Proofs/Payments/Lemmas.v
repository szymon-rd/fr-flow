Require Export FrFlowGen.Payments.Readings.
Require Export FrFlowGen.Payments.Code.
Require Import FrFlowGen.Payments.Code.Functions.
Require Import FrFlow.Rules.Sequential FrFlow.Rules.Among.

(** What the proofs of the payment stream share: what the code of the consumer's offsets and of the card limits
    computes. Each function of the code is gone through as it runs, alone, from a state in which its arguments
    are read as typed values; of each member this says which function it computes (`Lemmas_<member>_is`). *)

(** ** The consumer's offsets *)

(** `committed` is what the object holds as it. *)
Lemma Lemmas_committed_runs :
  Computes.models (Conforms.run Code_classes) r_ConsumerOffsets p_nil r_Z
    (Member "payments.CommittedOffset" "committed" "") (fun s a => (ConsumerOffsets_committed s, s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field Code_table Code_classes t Code_functions.
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hst].
Qed.

(** `commit` moves the committed offset one past the offset given, where it is at it. Every object of another
    class is as it was. *)
Lemma Lemmas_commit t (σ : state) on st off :
  read r_ConsumerOffsets (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit"))
       (VList [on; vbig off])) σ
    (fun res σ' => res = inr VUnit /\
       read r_ConsumerOffsets (s_obj σ') on =
         Some (ite (ConsumerOffsets_committed st = off) (ConsumerOffsets_mk (off + 1)) st) /\
       forall cs, existsb (String.eqb "payments.CommittedOffset") cs = false -> agree cs (s_obj σ) (s_obj σ')).
Proof.
  intros Hs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table. alone_branch; alone_run Code_table.
  - alone_assign Code_table Code_classes t. alone_run Code_table. alone_end.
    apply Z.eqb_eq in E. subst z. split; [reflexivity |]. cbn [ConsumerOffsets_committed].
    rewrite ite_true by reflexivity. split; [read_close |].
    intros cs Hcs. exact (put_agree cs _ _ _ _ _ _ Hr Hcs Hput).
  - alone_end. apply Z.eqb_neq in E. split; [reflexivity |]. cbn [ConsumerOffsets_committed].
    rewrite ite_false by exact E. split; [exact Hst |]. intros cs _ r' c fs' Hr' _. exact Hr'.
Qed.

Lemma Lemmas_commit_runs :
  Computes.models (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit")
    (fun s a => (tt, ite (ConsumerOffsets_committed s = fst a) (ConsumerOffsets_mk (fst a + 1)) s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_commit; exact Hs |]. intros res σ' (-> & Hst & _).
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

Lemma Lemmas_Model_offsets_committed (committed : ConsumerOffsets -> Z) :
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets p_nil r_Z
    (Member "payments.CommittedOffset" "committed" "") (fun st a => (committed st, st)) ->
  forall s, committed s = ConsumerOffsets_committed s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_committed_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_offsets_commit (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  forall s off, commit s off = (tt, ite (ConsumerOffsets_committed s = off) (ConsumerOffsets_mk (off + 1)) s).
Proof. intros H s off. exact (computed_model _ _ _ _ _ _ _ Lemmas_commit_runs H eq_refl s (off, tt)). Qed.

(** ** The card limits: the code, run *)

(** `d => d.id == id`, in `decided`. *)
Lemma Lemmas_has_id t (σ : state) g vd d id vt :
  read r_Decision (s_obj σ) vd = Some d ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Fn stub_4 [("id#5", vstr id); ("this:java.lang.Object", vt); ("this:payments.CardLimits", vt);
                   ("this:payments.RecordedLimits", vt)] g) (VList [vd])) σ
    (fun r σ' => exists b, r = inr (VBool b) /\ (b = true <-> Decision_id_ d = id) /\ σ' = σ).
Proof.
  intros Hd. read_open Hd. read_plain.
  eapply (alone_function Code_table Code_classes t Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run Code_table. alone_end.
  exists (String.eqb s id). split; [reflexivity |]. split; [| reflexivity]. apply String.eqb_eq.
Qed.

(** `d => d.id == id && d.approved`, in `approved`. *)
Lemma Lemmas_approves t (σ : state) g vd d id vt :
  read r_Decision (s_obj σ) vd = Some d ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Fn stub_5 [("id#8", vstr id); ("this:java.lang.Object", vt); ("this:payments.CardLimits", vt);
                   ("this:payments.RecordedLimits", vt)] g) (VList [vd])) σ
    (fun r σ' => exists b, r = inr (VBool b) /\ (b = true <-> Decision_id_ d = id /\ Decision_approved d) /\ σ' = σ).
Proof.
  intros Hd. read_open Hd. read_plain.
  eapply (alone_function Code_table Code_classes t Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run Code_table. alone_branch; alone_run Code_table; alone_end.
  - apply String.eqb_eq in E. eexists. split; [reflexivity |]. split; [| reflexivity]. cbn. intuition congruence.
  - apply String.eqb_neq in E. eexists. split; [reflexivity |]. split; [| reflexivity]. cbn. intuition congruence.
Qed.

(** `d => d.approved && d.card == card && d.day == day`, in `spent`. *)
Lemma Lemmas_counted t (σ : state) g vd d card day vt :
  read r_Decision (s_obj σ) vd = Some d ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Fn stub_6 [("card#11", vstr card); ("day#12", vbig day); ("this:java.lang.Object", vt);
                   ("this:payments.CardLimits", vt); ("this:payments.RecordedLimits", vt)] g) (VList [vd])) σ
    (fun r σ' => exists b, r = inr (VBool b) /\
       (b = true <-> Decision_approved d /\ Decision_card d = card /\ Decision_day d = day) /\ σ' = σ).
Proof.
  intros Hd. read_open Hd. read_plain.
  eapply (alone_function Code_table Code_classes t Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run Code_table. alone_branch; alone_run Code_table; [alone_branch; alone_run Code_table |]; alone_end.
  all: eexists; split; [reflexivity |]; split; [| reflexivity]; cbn.
  - apply String.eqb_eq in E0. rewrite Z.eqb_eq. intuition congruence.
  - apply String.eqb_neq in E0. intuition congruence.
  - intuition congruence.
Qed.

(** `(sum, d) => sum + d.amount`, in `spent`. *)
Lemma Lemmas_added t (σ : state) g sc vd d sum :
  read r_Decision (s_obj σ) vd = Some d ->
  total (Conforms.run Code_classes) t (Conforms.run Code_classes (Fn stub_7 sc g) (VList [vbig sum; vd])) σ
    (fun r σ' => r = inr (vbig (sum + Decision_amount d)) /\ σ' = σ).
Proof.
  intros Hd. read_open Hd. read_plain.
  eapply (alone_function Code_table Code_classes t Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run Code_table. alone_end. auto.
Qed.

(** `decided`: whether a decision is of the id, and nothing changes. *)
Lemma Lemmas_decided t (σ : state) on st id :
  read r_CardLimits (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.RecordedLimits" "decided" "java.lang.String:scala.Boolean"))
       (VList [on; vstr id])) σ
    (fun r σ' => σ' = σ /\ exists b, r = inr (VBool b) /\
       (b = true <-> exists d, In d (CardLimits_decisions st) /\ Decision_id_ d = id)).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv0 as (ws & -> & Hws).
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  eapply (alone_exists Code_table Code_classes t (fun σ' => σ' = σ))
    with (f := tested_as r_Decision (s_obj σ)
                 (fun d => if excluded_middle_informative (Decision_id_ d = id) then true else false));
    [reflexivity | reflexivity | |].
  - intros x σ1 Hin ->. destruct (read_all_in _ _ _ _ _ Hws Hin) as (d & Hd & _).
    eapply total_wand; [eapply Lemmas_has_id; exact Hd |]. intros res σ' (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity]. unfold tested_as. rewrite Hd. symmetry.
    apply test_of. exact Hb.
  - intros σ' ->. alone_run Code_table. alone_end. subst. split; [reflexivity |]. eexists. split; [reflexivity |].
    rewrite (read_all_existsb _ _ _ _ _ _ Hws (tested_as_tests _ _ _ _)). rewrite existsb_exists.
    cbn [CardLimits_decisions]. split; intros (d & Hin & Hd); exists d; (split; [exact Hin |]).
    + apply (proj1 (test_true _)). exact Hd.
    + apply (proj2 (test_true _)). exact Hd.
Qed.

(** `approved`: whether a decision of the id approves, and nothing changes. *)
Lemma Lemmas_approved t (σ : state) on st id :
  read r_CardLimits (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.RecordedLimits" "approved" "java.lang.String:scala.Boolean"))
       (VList [on; vstr id])) σ
    (fun r σ' => σ' = σ /\ exists b, r = inr (VBool b) /\
       (b = true <-> exists d, In d (CardLimits_decisions st) /\ Decision_id_ d = id /\ Decision_approved d)).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv0 as (ws & -> & Hws).
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  eapply (alone_exists Code_table Code_classes t (fun σ' => σ' = σ))
    with (f := tested_as r_Decision (s_obj σ) (fun d =>
                 if excluded_middle_informative (Decision_id_ d = id /\ Decision_approved d) then true else false));
    [reflexivity | reflexivity | |].
  - intros x σ1 Hin ->. destruct (read_all_in _ _ _ _ _ Hws Hin) as (d & Hd & _).
    eapply total_wand; [eapply Lemmas_approves; exact Hd |]. intros res σ' (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity]. unfold tested_as. rewrite Hd. symmetry.
    apply test_of. exact Hb.
  - intros σ' ->. alone_run Code_table. alone_end. subst. split; [reflexivity |]. eexists. split; [reflexivity |].
    rewrite (read_all_existsb _ _ _ _ _ _ Hws (tested_as_tests _ _ _ _)). rewrite existsb_exists.
    cbn [CardLimits_decisions]. split; intros (d & Hin & Hd); exists d; (split; [exact Hin |]).
    + apply (proj1 (test_true _)). exact Hd.
    + apply (proj2 (test_true _)). exact Hd.
Qed.

(** `spent`: the sum of the approved decisions of the card and the day, and nothing changes. *)
Lemma Lemmas_spent t (σ : state) on st card day :
  read r_CardLimits (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt"))
       (VList [on; vstr card; vbig day])) σ
    (fun r σ' => σ' = σ /\ r = inr (vbig (List_foldl (fun sum d => sum + Decision_amount d) 0
       (List_filter (fun d => Decision_approved d /\ Decision_card d = card /\ Decision_day d = day)
          (CardLimits_decisions st))))).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv0 as (ws & -> & Hws).
  unfold List_foldl, List_filter. cbn [CardLimits_decisions].
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  eapply (alone_filter Code_table Code_classes t (fun σ' => σ' = σ))
    with (f := tested_as r_Decision (s_obj σ) (fun d => if excluded_middle_informative
                 (Decision_approved d /\ Decision_card d = card /\ Decision_day d = day) then true else false));
    [reflexivity | reflexivity | |].
  - intros x σ1 Hin ->. destruct (read_all_in _ _ _ _ _ Hws Hin) as (d & Hd & _).
    eapply total_wand; [eapply Lemmas_counted; exact Hd |]. intros res σ' (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity]. unfold tested_as. rewrite Hd. symmetry.
    apply test_of. exact Hb.
  - intros σ1 ->. alone_run Code_table.
    pose proof (read_all_filter _ _ _ _ _ _ Hws (tested_as_tests r_Decision (s_obj σ) ws (fun d =>
      if excluded_middle_informative (Decision_approved d /\ Decision_card d = card /\ Decision_day d = day)
      then true else false))) as Hall.
    eapply (alone_fold Code_table Code_classes t (fun σ' => σ' = σ))
      with (g := fun acc x => match read r_Z (s_obj σ) acc, read r_Decision (s_obj σ) x with
                              | Some sum, Some d => vbig (sum + Decision_amount d)
                              | _, _ => acc
                              end)
           (J := fun acc => exists sum, acc = vbig sum);
      [reflexivity | reflexivity | exists 0; reflexivity | |].
    + intros acc x σ1 Hin [sum ->] ->. subst. destruct (read_all_in _ _ _ _ _ Hall Hin) as (d & Hd & _).
      eapply total_wand; [eapply Lemmas_added; exact Hd |]. intros r0 σ' [-> ->]. rewrite Hd. cbn. eauto.
    + intros σ1 -> _. alone_run Code_table. alone_end. split; [reflexivity |]. f_equal. subst.
      eapply (read_Z_inv (s_obj σ)), (read_all_fold r_Decision r_Z); [exact Hall | | reflexivity].
      intros acc b v x Hacc _ Hx. rewrite Hacc, Hx. reflexivity.
Qed.

(** `dailyLimit` is what the object holds as it. *)
Lemma Lemmas_dailyLimit_runs :
  Computes.models (Conforms.run Code_classes) r_CardLimits p_nil r_Z
    (Member "payments.RecordedLimits" "dailyLimit" "") (fun s a => (CardLimits_dailyLimit s, s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field Code_table Code_classes t Code_functions.
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hst].
Qed.

(** `Decision(...)`: a new object, read as that decision; every object there was is as it was. *)
Lemma Lemmas_new_Decision t (σ : state) id card day amount b (P : Prop) :
  (b = true <-> P) ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "payments.Decision$" "apply"
          "java.lang.String,java.lang.String,scala.math.BigInt,scala.math.BigInt,scala.Boolean:payments.Decision"))
       (VList [VObj (Ref "payments.Decision$" 2); vstr id; vstr card; vbig day; vbig amount; VBool b])) σ
    (fun res σ' => exists v, res = inr v /\ extends (s_obj σ) (s_obj σ') /\
       read r_Decision (s_obj σ') v = Some (Decision_mk id card day amount P)).
Proof.
  intros HP.
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_make Code_table Code_classes t Code_functions.
  alone_run Code_table. alone_assign Code_table Code_classes t. alone_run Code_table.
  alone_assign Code_table Code_classes t. alone_run Code_table.
  alone_assign Code_table Code_classes t. alone_run Code_table.
  alone_assign Code_table Code_classes t. alone_run Code_table.
  alone_assign Code_table Code_classes t. alone_run Code_table.
  alone_made. alone_run Code_table. alone_end.
  pose proof (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _
    (put_again _ _ _ _ _ _ Hput Hput0) Hput1) Hput2) Hput3) Hput4) as Hall.
  eexists. split; [reflexivity |]. split; [exact (put_extends _ _ _ _ Hnone Hall) |]. read_close.
  apply read_prop_of. exact HP.
Qed.

(** ** The card limits: what each member computes *)

Lemma Lemmas_decided_runs :
  Computes.models (Conforms.run Code_classes) r_CardLimits (p_cons r_string p_nil) r_prop
    (Member "payments.RecordedLimits" "decided" "java.lang.String:scala.Boolean")
    (fun s a => ((exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = fst a), s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_decided; exact Hs |]. intros res σ' (-> & b & -> & Hb).
  eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hs].
Qed.

Lemma Lemmas_approved_runs :
  Computes.models (Conforms.run Code_classes) r_CardLimits (p_cons r_string p_nil) r_prop
    (Member "payments.RecordedLimits" "approved" "java.lang.String:scala.Boolean")
    (fun s a => ((exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = fst a /\ Decision_approved d), s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_approved; exact Hs |]. intros res σ' (-> & b & -> & Hb).
  eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hs].
Qed.

Lemma Lemmas_spent_runs :
  Computes.models (Conforms.run Code_classes) r_CardLimits (p_cons r_string (p_cons r_Z p_nil)) r_Z
    (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt")
    (fun s a => (List_foldl (fun sum d => sum + Decision_amount d) 0
      (List_filter (fun d => Decision_approved d /\ Decision_card d = fst a /\ Decision_day d = fst (snd a))
         (CardLimits_decisions s)), s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_spent; exact Hs |]. intros res σ' [-> ->].
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hs].
Qed.

(** `authorise`: a payment not yet decided is decided, approved exactly when it fits what its card may still
    spend that day, the decision put last; then what is decided of the payment is answered. Every object there
    was of a class other than the limits' is as it was. *)
Lemma Lemmas_authorise t (σ : state) on vp st p :
  read r_CardLimits (s_obj σ) on = Some st -> read r_Payment (s_obj σ) vp = Some p ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean"))
       (VList [on; vp])) σ
    (fun res σ' =>
       let after := ite (exists d, In d (CardLimits_decisions st) /\ Decision_id_ d = Payment_id_ p) st
         (CardLimits_mk (CardLimits_dailyLimit st) (CardLimits_decisions st ++
            [Decision_mk (Payment_id_ p) (Payment_card p) (Payment_day p) (Payment_amount p)
               (List_foldl (fun sum d => sum + Decision_amount d) 0
                  (List_filter (fun d => Decision_approved d /\ Decision_card d = Payment_card p /\
                     Decision_day d = Payment_day p) (CardLimits_decisions st)) + Payment_amount p <=
                CardLimits_dailyLimit st)])%list) in
       exists b, res = inr (VBool b) /\
         (b = true <->
            exists d, In d (CardLimits_decisions after) /\ Decision_id_ d = Payment_id_ p /\ Decision_approved d) /\
         read r_CardLimits (s_obj σ') on = Some after /\
         forall cs, existsb (String.eqb "payments.RecordedLimits") cs = false -> agree cs (s_obj σ) (s_obj σ')).
Proof.
  intros Hs Hv. rename vp into vp0. pose proof Hs as Hst.
  read_open Hv. read_plain. read_open Hs. read_plain. apply read_list_inv in Hv0 as (ws & -> & Hws).
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_called Lemmas_spent; [exact Hst |]. intros res σ1 [-> Hres].
  match type of Hres with _ = inr (vbig ?n) => remember n as spent eqn:Espent end. subst res.
  alone_run Code_table.
  alone_called Lemmas_decided; [exact Hst |]. intros res σ1 (-> & b & -> & Hb).
  alone_run Code_table. alone_branch.
  - assert (b = false) as -> by (destruct b; [discriminate | reflexivity]).
    alone_run Code_table.
    alone_called Lemmas_new_Decision; [apply Z.leb_le |]. intros res σ1 (vd & -> & Hext & Hvd).
    alone_run Code_table.
    pose proof (Hext _ _ Hr0) as Hlimits. pose proof (Hext _ _ Hr) as Hpayment.
    alone_assign Code_table Code_classes t.
    assert (s_obj σ0 r = Some ("payments.Payment", vs)) as Hpayment0.
    { rewrite (proj2 Hput r); [exact Hpayment |]. intros ->. rewrite Hr in Hr0. discriminate. }
    alone_run Code_table.
    assert (read r_CardLimits (s_obj σ0) (VObj (Ref "payments.RecordedLimits" r0)) =
      Some (CardLimits_mk z2 (l ++ [Decision_mk s s0 z1 z0 (spent + z0 <= z2)])%list)) as Hst0.
    { read_close. subst vs1. eapply (read_put _ _ _ _ _ _ _ _ _ Hlimits Hput); [reflexivity |].
      apply read_list_of, read_all_app; [exact (kept_extends (r_list r_Decision) _ _ (VList ws) _ Hws Hext) |].
      apply read_all_cons; [exact Hvd | reflexivity]. }
    alone_called Lemmas_approved; [exact Hst0 |]. intros res σ3 (-> & b2 & -> & Hb2).
    alone_run Code_table. alone_end. subst spent. cbv zeta.
    cbn [CardLimits_decisions CardLimits_dailyLimit Payment_id_ Payment_card Payment_day Payment_amount].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    exists b2. split; [reflexivity |]. split; [exact Hb2 |]. split; [exact Hst0 |].
    intros cs Hcs r' c fs' Hr' Hin.
    apply (put_agree cs _ _ _ _ _ _ Hlimits Hcs Hput r' c fs'); [apply Hext; exact Hr' | exact Hin].
  - assert (b = true) as -> by (destruct b; [reflexivity | discriminate]).
    alone_run Code_table.
    alone_called Lemmas_approved; [exact Hst |]. intros res σ3 (-> & b2 & -> & Hb2).
    alone_run Code_table. alone_end. cbv zeta.
    cbn [CardLimits_decisions CardLimits_dailyLimit Payment_id_ Payment_card Payment_day Payment_amount].
    rewrite ite_true by (apply (proj1 Hb); reflexivity).
    exists b2. split; [reflexivity |]. split; [exact Hb2 |]. split; [exact Hst |].
    intros cs _ r' c fs' Hr' _. exact Hr'.
Qed.

Lemma Lemmas_authorise_runs :
  Computes.models (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun s a =>
       let after := ite (exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ (fst a)) s
         (CardLimits_mk (CardLimits_dailyLimit s) (CardLimits_decisions s ++
            [Decision_mk (Payment_id_ (fst a)) (Payment_card (fst a)) (Payment_day (fst a)) (Payment_amount (fst a))
               (List_foldl (fun sum d => sum + Decision_amount d) 0
                  (List_filter (fun d => Decision_approved d /\ Decision_card d = Payment_card (fst a) /\
                     Decision_day d = Payment_day (fst a)) (CardLimits_decisions s)) + Payment_amount (fst a) <=
                CardLimits_dailyLimit s)])%list) in
       ((exists d, In d (CardLimits_decisions after) /\ Decision_id_ d = Payment_id_ (fst a) /\ Decision_approved d),
        after)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_authorise; [exact Hs | exact Hv] |]. intros res σ' (b & -> & Hb & Hst & _).
  eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hst].
Qed.

Lemma Lemmas_Model_limits_decided (decided : CardLimits -> string -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string p_nil) r_prop
    (Member "payments.RecordedLimits" "decided" "java.lang.String:scala.Boolean")
    (fun st a => (decided st (fst a), st)) ->
  forall s id, decided s id = exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = id.
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_decided_runs H eq_refl s (id, tt))). Qed.

Lemma Lemmas_Model_limits_approved (approved : CardLimits -> string -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string p_nil) r_prop
    (Member "payments.RecordedLimits" "approved" "java.lang.String:scala.Boolean")
    (fun st a => (approved st (fst a), st)) ->
  forall s id, approved s id =
    exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = id /\ Decision_approved d.
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_approved_runs H eq_refl s (id, tt))). Qed.

Lemma Lemmas_Model_limits_spent (spent : CardLimits -> string -> Z -> Z) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string (p_cons r_Z p_nil)) r_Z
    (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt")
    (fun st a => (spent st (fst a) (fst (snd a)), st)) ->
  forall s card day, spent s card day =
    List_foldl (fun sum d => sum + Decision_amount d) 0
      (List_filter (fun d => Decision_approved d /\ Decision_card d = card /\ Decision_day d = day)
         (CardLimits_decisions s)).
Proof.
  intros H s card day. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_spent_runs H eq_refl s (card, (day, tt)))).
Qed.

Lemma Lemmas_Model_limits_dailyLimit (dailyLimit : CardLimits -> Z) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits p_nil r_Z
    (Member "payments.RecordedLimits" "dailyLimit" "") (fun st a => (dailyLimit st, st)) ->
  forall s, dailyLimit s = CardLimits_dailyLimit s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_dailyLimit_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_limits_authorise (authorise : CardLimits -> Payment -> Prop * CardLimits) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  forall s p, authorise s p =
    let after := ite (exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p) s
      (CardLimits_mk (CardLimits_dailyLimit s) (CardLimits_decisions s ++
         [Decision_mk (Payment_id_ p) (Payment_card p) (Payment_day p) (Payment_amount p)
            (List_foldl (fun sum d => sum + Decision_amount d) 0
               (List_filter (fun d => Decision_approved d /\ Decision_card d = Payment_card p /\
                  Decision_day d = Payment_day p) (CardLimits_decisions s)) + Payment_amount p <=
             CardLimits_dailyLimit s)])%list) in
    ((exists d, In d (CardLimits_decisions after) /\ Decision_id_ d = Payment_id_ p /\ Decision_approved d), after).
Proof. intros H s p. exact (computed_model _ _ _ _ _ _ _ Lemmas_authorise_runs H eq_refl s (p, tt)). Qed.

(** Authorising a payment, in its two cases: it was decided, and the answer is what was decided of it and nothing
    changes; or it was not, and a decision of it is put last, approved exactly when the payment fits what its
    card may still spend that day. *)
Lemma Lemmas_authorise_cases (authorise : CardLimits -> Payment -> Prop * CardLimits) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  forall s p,
  ((exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p) /\
     authorise s p =
       ((exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p /\ Decision_approved d), s)) \/
  (~ (exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p) /\
     exists dec, Decision_id_ dec = Payment_id_ p /\ Decision_card dec = Payment_card p /\
       Decision_day dec = Payment_day p /\ Decision_amount dec = Payment_amount p /\
       (Decision_approved dec <->
          List_foldl (fun sum d => sum + Decision_amount d) 0
            (List_filter (fun d => Decision_approved d /\ Decision_card d = Payment_card p /\
               Decision_day d = Payment_day p)
               (CardLimits_decisions s)) + Payment_amount p <=
          CardLimits_dailyLimit s) /\
       authorise s p =
         ((exists d, In d (CardLimits_decisions s ++ [dec])%list /\ Decision_id_ d = Payment_id_ p /\
             Decision_approved d),
          CardLimits_mk (CardLimits_dailyLimit s) (CardLimits_decisions s ++ [dec])%list)).
Proof.
  intros H s p. rewrite (Lemmas_Model_limits_authorise _ H). cbv zeta.
  destruct (classic (exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p))
    as [was | wasnt].
  - left. split; [exact was |]. rewrite (ite_true _ _ _ was). reflexivity.
  - right. split; [exact wasnt |]. rewrite (ite_false _ _ _ wasnt).
    refine (ex_intro _ (Decision_mk _ _ _ _ _) _). cbn [Decision_id_ Decision_card Decision_day Decision_amount
      Decision_approved CardLimits_decisions CardLimits_dailyLimit].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply iff_refl | reflexivity].
Qed.

(** ** The ledger: the code, run *)

(** `posted`: whether the id is among those marked, and nothing changes. *)
Lemma Lemmas_posted t (σ : state) on st id :
  read r_Ledger (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.PostingLedger" "posted" "java.lang.String:scala.Boolean"))
       (VList [on; vstr id])) σ
    (fun r σ' => σ' = σ /\ exists b, r = inr (VBool b) /\ (b = true <-> In id (Ledger_marked st))).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv as (ps & -> & Hps).
  apply read_list_inv in Hv0 as (ms & -> & Hms).
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  remember (tested_as r_string (s_obj σ) (fun m => String.eqb m id)) as same eqn:Esame.
  eapply (alone_contains Code_table Code_classes t (fun σ' => σ' = σ)) with (f := same);
    [reflexivity | reflexivity | |].
  - intros y σ1 Hin ->. destruct (read_all_in _ _ _ _ _ Hms Hin) as (m & Hm & _). pose proof Hm as Hy.
    apply read_string_inv in Hy. subst y same. apply yields_ret. unfold tested_as. rewrite Hm. split; reflexivity.
  - intros σ' ->. alone_run Code_table. alone_end. split; [reflexivity |]. eexists. split; [reflexivity |].
    subst. rewrite (read_all_existsb _ _ _ _ _ _ Hms (tested_as_tests _ _ _ _)). rewrite existsb_exists.
    cbn [Ledger_marked]. split.
    + intros (m & Hin & E). apply String.eqb_eq in E. subst m. exact Hin.
    + intros Hin. exists id. split; [exact Hin | apply String.eqb_refl].
Qed.

(** `x => x.payment == id`, in `postingsOf`. *)
Lemma Lemmas_of_payment t (σ : state) g vx x id vt :
  read r_Posting (s_obj σ) vx = Some x ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Fn stub_2 [("id#6", vstr id); ("this:java.lang.Object", vt); ("this:payments.Ledger", vt);
                   ("this:payments.PostingLedger", vt)] g) (VList [vx])) σ
    (fun r σ' => exists b, r = inr (VBool b) /\ (b = true <-> Posting_payment x = id) /\ σ' = σ).
Proof.
  intros Hx. read_open Hx. read_plain.
  eapply (alone_function Code_table Code_classes t Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run Code_table. alone_end.
  exists (String.eqb s id). split; [reflexivity |]. split; [| reflexivity]. apply String.eqb_eq.
Qed.

(** `(sum, x) => sum + x.amount`, in `total`. *)
Lemma Lemmas_summed t (σ : state) g sc vx x sum :
  read r_Posting (s_obj σ) vx = Some x ->
  total (Conforms.run Code_classes) t (Conforms.run Code_classes (Fn stub_3 sc g) (VList [vbig sum; vx])) σ
    (fun r σ' => r = inr (vbig (sum + Posting_amount x)) /\ σ' = σ).
Proof.
  intros Hx. read_open Hx. read_plain.
  eapply (alone_function Code_table Code_classes t Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run Code_table. alone_end. auto.
Qed.

(** `postingsOf`: the postings of the payment, in their order, and nothing changes. *)
Lemma Lemmas_postingsOf t (σ : state) on st id :
  read r_Ledger (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "payments.PostingLedger" "postingsOf" "java.lang.String:scala.collection.immutable.List"))
       (VList [on; vstr id])) σ
    (fun r σ' => σ' = σ /\ exists v, r = inr v /\ read (r_list r_Posting) (s_obj σ) v =
       Some (List_filter (fun x => Posting_payment x = id) (Ledger_postings st))).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv as (ps & -> & Hps).
  unfold List_filter. cbn [Ledger_postings].
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  eapply (alone_filter Code_table Code_classes t (fun σ' => σ' = σ))
    with (f := tested_as r_Posting (s_obj σ) (fun x =>
                 if excluded_middle_informative (Posting_payment x = id) then true else false));
    [reflexivity | reflexivity | |].
  - intros y σ1 Hin ->. destruct (read_all_in _ _ _ _ _ Hps Hin) as (x & Hx & _).
    eapply total_wand; [eapply Lemmas_of_payment; exact Hx |]. intros res σ' (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity]. unfold tested_as. rewrite Hx. symmetry.
    apply test_of. exact Hb.
  - intros σ1 ->. alone_run Code_table. alone_end. split; [reflexivity |]. eexists. split; [reflexivity |].
    subst. apply read_list_of. exact (read_all_filter _ _ _ _ _ _ Hps (tested_as_tests _ _ _ _)).
Qed.

(** `total`: the sum of every posting, and nothing changes. *)
Lemma Lemmas_total t (σ : state) on st :
  read r_Ledger (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.PostingLedger" "total" ":scala.math.BigInt"))
       (VList [on])) σ
    (fun r σ' => σ' = σ /\
       r = inr (vbig (List_foldl (fun sum x => sum + Posting_amount x) 0 (Ledger_postings st)))).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv as (ps & -> & Hps).
  unfold List_foldl. cbn [Ledger_postings].
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  eapply (alone_fold Code_table Code_classes t (fun σ' => σ' = σ))
    with (g := fun acc x => match read r_Z (s_obj σ) acc, read r_Posting (s_obj σ) x with
                            | Some sum, Some p => vbig (sum + Posting_amount p)
                            | _, _ => acc
                            end)
         (J := fun acc => exists sum, acc = vbig sum);
    [reflexivity | reflexivity | exists 0; reflexivity | |].
  - intros acc y σ1 Hin [sum ->] ->. destruct (read_all_in _ _ _ _ _ Hps Hin) as (x & Hx & _).
    eapply total_wand; [eapply Lemmas_summed; exact Hx |]. intros r0 σ' [-> ->]. rewrite Hx. cbn. eauto.
  - intros σ1 -> _. alone_run Code_table. alone_end. split; [reflexivity |]. f_equal. subst.
    eapply (read_Z_inv (s_obj σ)), (read_all_fold r_Posting r_Z); [exact Hps | | reflexivity].
    intros acc b v x Hacc _ Hx. rewrite Hacc, Hx. reflexivity.
Qed.

(** `Account.OfCard(card)`: a new object, read as that account; every object there was is as it was. *)
Lemma Lemmas_new_OfCard t (σ : state) card :
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "payments.Account$.OfCard$" "apply" "java.lang.String:payments.Account$.OfCard"))
       (VList [VObj (Module "payments.Account$.OfCard$"); vstr card])) σ
    (fun res σ' => exists v, res = inr v /\ extends (s_obj σ) (s_obj σ') /\
       read r_Account (s_obj σ') v = Some (Account_OfCard card)).
Proof.
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_make Code_table Code_classes t Code_functions.
  alone_run Code_table. alone_assign Code_table Code_classes t. alone_run Code_table.
  apply alone_call, total_bind; eapply (alone_init Code_table Code_classes t Code_functions eq_refl);
    [reflexivity | reflexivity |].
  alone_run Code_table. alone_made. alone_run Code_table. alone_made. alone_run Code_table. alone_end.
  eexists. split; [reflexivity |]. split; [exact (put_extends _ _ _ _ Hnone (put_again _ _ _ _ _ _ Hput Hput0)) |].
  unfold r_Account. apply read_iso_from. lazy beta iota. apply read_inl.
  eapply read_object_of; [eassumption |]. repeat (eapply read_field_of; [eassumption | |]); reflexivity.
Qed.

(** `Account.OfMerchant(merchant)`: a new object, read as that account; every object there was is as it was. *)
Lemma Lemmas_new_OfMerchant t (σ : state) merchant :
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "payments.Account$.OfMerchant$" "apply" "java.lang.String:payments.Account$.OfMerchant"))
       (VList [VObj (Module "payments.Account$.OfMerchant$"); vstr merchant])) σ
    (fun res σ' => exists v, res = inr v /\ extends (s_obj σ) (s_obj σ') /\
       read r_Account (s_obj σ') v = Some (Account_OfMerchant merchant)).
Proof.
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_make Code_table Code_classes t Code_functions.
  alone_run Code_table. alone_assign Code_table Code_classes t. alone_run Code_table.
  apply alone_call, total_bind; eapply (alone_init Code_table Code_classes t Code_functions eq_refl);
    [reflexivity | reflexivity |].
  alone_run Code_table. alone_made. alone_run Code_table. alone_made. alone_run Code_table. alone_end.
  eexists. split; [reflexivity |]. split; [exact (put_extends _ _ _ _ Hnone (put_again _ _ _ _ _ _ Hput Hput0)) |].
  unfold r_Account. apply read_iso_from. lazy beta iota. apply read_inr.
  eapply read_object_of; [eassumption |]. repeat (eapply read_field_of; [eassumption | |]); reflexivity.
Qed.

(** `Posting(payment, account, amount)`: a new object, read as that posting; every object there was is as it
    was. *)
Lemma Lemmas_new_Posting t (σ : state) n payment va account amount :
  read r_Account (s_obj σ) va = Some account ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "payments.Posting$" "apply"
          "java.lang.String,payments.Account,scala.math.BigInt:payments.Posting"))
       (VList [VObj (Ref "payments.Posting$" n); vstr payment; va; vbig amount])) σ
    (fun res σ' => exists v, res = inr v /\ extends (s_obj σ) (s_obj σ') /\
       read r_Posting (s_obj σ') v = Some (Posting_mk payment account amount)).
Proof.
  intros Ha.
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_make Code_table Code_classes t Code_functions.
  alone_run Code_table. alone_assign Code_table Code_classes t. alone_run Code_table.
  alone_assign Code_table Code_classes t. alone_run Code_table.
  alone_assign Code_table Code_classes t. alone_run Code_table.
  alone_made. alone_run Code_table. alone_end.
  pose proof (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ Hput Hput0) Hput1) Hput2) as Hall.
  pose proof (put_extends _ _ _ _ Hnone Hall) as Hext.
  eexists. split; [reflexivity |]. split; [exact Hext |]. read_close.
  exact (kept_extends r_Account _ _ _ _ Ha Hext).
Qed.

(** `post`: a payment not marked gets its two sides, put last, and its mark, put first; one marked changes
    nothing. Every object there was of a class other than the ledger's is as it was. *)
Lemma Lemmas_post t (σ : state) on vp st p :
  read r_Ledger (s_obj σ) on = Some st -> read r_Payment (s_obj σ) vp = Some p ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit"))
       (VList [on; vp])) σ
    (fun res σ' => res = inr VUnit /\
       read r_Ledger (s_obj σ') on = Some (ite (In (Payment_id_ p) (Ledger_marked st)) st
         (Ledger_mk (Ledger_postings st ++
            [Posting_mk (Payment_id_ p) (Account_OfCard (Payment_card p)) (- Payment_amount p);
             Posting_mk (Payment_id_ p) (Account_OfMerchant (Payment_merchant p)) (Payment_amount p)])%list
            (Payment_id_ p :: Ledger_marked st))) /\
       forall cs, existsb (String.eqb "payments.PostingLedger") cs = false -> agree cs (s_obj σ) (s_obj σ')).
Proof.
  intros Hs Hv. pose proof Hs as Hst.
  read_open Hv. read_plain. read_open Hs. read_plain. apply read_list_inv in Hv as (ps & -> & Hps).
  apply read_list_inv in Hv0 as (ms & -> & Hms).
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_called Lemmas_posted; [exact Hst |]. intros res σ1 (-> & b & -> & Hb).
  alone_run Code_table. alone_branch.
  - assert (b = false) as -> by (destruct b; [discriminate | reflexivity]).
    alone_run Code_table.
    alone_called Lemmas_new_OfCard. intros res σ1 (va & -> & Hext1 & Hva).
    pose proof (Hext1 _ _ Hr) as Hpay1. alone_run Code_table.
    alone_called Lemmas_new_Posting; [exact Hva |]. intros res σ2 (vp1 & -> & Hext2 & Hside1).
    pose proof (Hext2 _ _ Hpay1) as Hpay2. alone_run Code_table.
    alone_called Lemmas_new_OfMerchant. intros res σ3 (vb & -> & Hext3 & Hvb).
    pose proof (Hext3 _ _ Hpay2) as Hpay3. alone_run Code_table.
    alone_called Lemmas_new_Posting; [exact Hvb |]. intros res σ4 (vp2 & -> & Hext4 & Hside2).
    pose proof (Hext4 _ _ Hpay3) as Hpay4.
    pose proof (extends_trans _ _ _ (extends_trans _ _ _ (extends_trans _ _ _ Hext1 Hext2) Hext3) Hext4) as Hext.
    pose proof (Hext _ _ Hr0) as Hledger. alone_run Code_table.
    alone_assign Code_table Code_classes t.
    assert (s_obj σ0 r = Some ("payments.Payment", vs)) as Hpay5.
    { rewrite (proj2 Hput r); [exact Hpay4 |]. intros ->. rewrite Hr in Hr0. discriminate. }
    alone_run Code_table. alone_assign Code_table Code_classes t. alone_run Code_table. alone_end.
    split; [reflexivity |].
    cbn [Ledger_postings Ledger_marked Payment_id_ Payment_card Payment_merchant Payment_amount].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    pose proof (put_again _ _ _ _ _ _ Hput Hput0) as Hall. subst vs1. split.
    + read_close.
      * eapply (read_put (r_list r_Posting) _ _ _ _ _ _ _ _ Hledger Hall); [reflexivity |].
        apply read_list_of, read_all_app; [exact (kept_extends (r_list r_Posting) _ _ (VList ps) _ Hps Hext) |].
        apply read_all_cons; [| apply read_all_cons; [exact Hside2 | reflexivity]].
        exact (kept_extends r_Posting _ _ _ _ Hside1 (extends_trans _ _ _ Hext3 Hext4)).
      * eapply (read_put (r_list r_string) _ _ _ _ _ _ _ _ Hledger Hall); [reflexivity |].
        apply read_list_of, read_all_cons; [reflexivity |].
        exact (kept_extends (r_list r_string) _ _ (VList ms) _ Hms Hext).
    + intros cs Hcs r' c fs' Hr' Hin.
      apply (put_agree cs _ _ _ _ _ _ Hledger Hcs Hall r' c fs'); [apply Hext; exact Hr' | exact Hin].
  - assert (b = true) as -> by (destruct b; [reflexivity | discriminate]).
    alone_run Code_table. alone_end. split; [reflexivity |]. cbn [Ledger_postings Ledger_marked Payment_id_].
    rewrite ite_true by (apply (proj1 Hb); reflexivity). split; [exact Hst |]. intros cs _ r' c fs' Hr' _. exact Hr'.
Qed.

(** ** The ledger: what each member computes *)

Lemma Lemmas_posted_runs :
  Computes.models (Conforms.run Code_classes) r_Ledger (p_cons r_string p_nil) r_prop
    (Member "payments.PostingLedger" "posted" "java.lang.String:scala.Boolean")
    (fun s a => (In (fst a) (Ledger_marked s), s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_posted; exact Hs |]. intros res σ' (-> & b & -> & Hb).
  eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hs].
Qed.

Lemma Lemmas_postingsOf_runs :
  Computes.models (Conforms.run Code_classes) r_Ledger (p_cons r_string p_nil) (r_list r_Posting)
    (Member "payments.PostingLedger" "postingsOf" "java.lang.String:scala.collection.immutable.List")
    (fun s a => (List_filter (fun x => Posting_payment x = fst a) (Ledger_postings s), s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_postingsOf; exact Hs |]. intros res σ' (-> & v & -> & Hv).
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hs].
Qed.

Lemma Lemmas_total_runs :
  Computes.models (Conforms.run Code_classes) r_Ledger p_nil r_Z
    (Member "payments.PostingLedger" "total" ":scala.math.BigInt")
    (fun s a => (List_foldl (fun sum x => sum + Posting_amount x) 0 (Ledger_postings s), s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_total; exact Hs |]. intros res σ' [-> ->].
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hs].
Qed.

Lemma Lemmas_post_runs :
  Computes.models (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit")
    (fun s a => (tt, ite (In (Payment_id_ (fst a)) (Ledger_marked s)) s
       (Ledger_mk (Ledger_postings s ++
          [Posting_mk (Payment_id_ (fst a)) (Account_OfCard (Payment_card (fst a))) (- Payment_amount (fst a));
           Posting_mk (Payment_id_ (fst a)) (Account_OfMerchant (Payment_merchant (fst a)))
             (Payment_amount (fst a))])%list
          (Payment_id_ (fst a) :: Ledger_marked s)))).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_post; [exact Hs | exact Hv] |]. intros res σ' (-> & Hst & _).
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

Lemma Lemmas_Model_ledger_posted (posted : Ledger -> string -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_string p_nil) r_prop
    (Member "payments.PostingLedger" "posted" "java.lang.String:scala.Boolean")
    (fun st a => (posted st (fst a), st)) ->
  forall s id, posted s id = In id (Ledger_marked s).
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_posted_runs H eq_refl s (id, tt))). Qed.

Lemma Lemmas_Model_ledger_postingsOf (postingsOf : Ledger -> string -> list Posting) :
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_string p_nil) (r_list r_Posting)
    (Member "payments.PostingLedger" "postingsOf" "java.lang.String:scala.collection.immutable.List")
    (fun st a => (postingsOf st (fst a), st)) ->
  forall s id, postingsOf s id = List_filter (fun x => Posting_payment x = id) (Ledger_postings s).
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_postingsOf_runs H eq_refl s (id, tt))). Qed.

Lemma Lemmas_Model_ledger_total (total : Ledger -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Ledger p_nil r_Z
    (Member "payments.PostingLedger" "total" ":scala.math.BigInt") (fun st a => (total st, st)) ->
  forall s, total s = List_foldl (fun sum x => sum + Posting_amount x) 0 (Ledger_postings s).
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_total_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_ledger_post (post : Ledger -> Payment -> unit * Ledger) :
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  forall s p, post s p = (tt, ite (In (Payment_id_ p) (Ledger_marked s)) s
    (Ledger_mk (Ledger_postings s ++
       [Posting_mk (Payment_id_ p) (Account_OfCard (Payment_card p)) (- Payment_amount p);
        Posting_mk (Payment_id_ p) (Account_OfMerchant (Payment_merchant p)) (Payment_amount p)])%list
       (Payment_id_ p :: Ledger_marked s))).
Proof. intros H s p. exact (computed_model _ _ _ _ _ _ _ Lemmas_post_runs H eq_refl s (p, tt)). Qed.

(** What `post` leaves, by whether the payment was posted already: the ledger as it was, or the ledger with the
    payment's two postings last and the payment marked. *)
Lemma Lemmas_post_cases (post : Ledger -> Payment -> unit * Ledger) :
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  forall s p,
    (In (Payment_id_ p) (Ledger_marked s) /\ snd (post s p) = s) \/
    (~ In (Payment_id_ p) (Ledger_marked s) /\
     snd (post s p) = Ledger_mk (Ledger_postings s ++
       [Posting_mk (Payment_id_ p) (Account_OfCard (Payment_card p)) (- Payment_amount p);
        Posting_mk (Payment_id_ p) (Account_OfMerchant (Payment_merchant p)) (Payment_amount p)])%list
       (Payment_id_ p :: Ledger_marked s)).
Proof.
  intros H s p. rewrite (Lemmas_Model_ledger_post _ H). cbn [snd].
  destruct (classic (In (Payment_id_ p) (Ledger_marked s))) as [was | wasnt].
  - left. split; [exact was | apply ite_true; exact was].
  - right. split; [exact wasnt | apply ite_false; exact wasnt].
Qed.

(** ** The parts a handler holds, called: by any function the code computes *)

Lemma Lemmas_authorise_called (authorise : CardLimits -> Payment -> Prop * CardLimits) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  forall t (σ : state) on vp st p,
  read r_CardLimits (s_obj σ) on = Some st -> read r_Payment (s_obj σ) vp = Some p ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean"))
       (VList [on; vp])) σ
    (fun res σ' => exists b, res = inr (VBool b) /\ (b = true <-> fst (authorise st p)) /\
       read r_CardLimits (s_obj σ') on = Some (snd (authorise st p)) /\
       forall cs, existsb (String.eqb "payments.RecordedLimits") cs = false -> agree cs (s_obj σ) (s_obj σ')).
Proof.
  intros C t σ on vp st p Hs Hv. rewrite (Lemmas_Model_limits_authorise _ C).
  eapply total_wand; [eapply Lemmas_authorise; [exact Hs | exact Hv] |]. intros res σ' H. exact H.
Qed.

Lemma Lemmas_post_called (post : Ledger -> Payment -> unit * Ledger) :
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  forall t (σ : state) on vp st p,
  read r_Ledger (s_obj σ) on = Some st -> read r_Payment (s_obj σ) vp = Some p ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit"))
       (VList [on; vp])) σ
    (fun res σ' => res = inr VUnit /\ read r_Ledger (s_obj σ') on = Some (snd (post st p)) /\
       forall cs, existsb (String.eqb "payments.PostingLedger") cs = false -> agree cs (s_obj σ) (s_obj σ')).
Proof.
  intros C t σ on vp st p Hs Hv. rewrite (Lemmas_Model_ledger_post _ C).
  eapply total_wand; [eapply Lemmas_post; [exact Hs | exact Hv] |]. intros res σ' H. exact H.
Qed.

Lemma Lemmas_commit_called (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  forall t (σ : state) on st off,
  read r_ConsumerOffsets (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes (Method (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit"))
       (VList [on; vbig off])) σ
    (fun res σ' => res = inr VUnit /\ read r_ConsumerOffsets (s_obj σ') on = Some (snd (commit st off)) /\
       forall cs, existsb (String.eqb "payments.CommittedOffset") cs = false -> agree cs (s_obj σ) (s_obj σ')).
Proof.
  intros C t σ on st off Hs. rewrite (Lemmas_Model_offsets_commit _ C).
  eapply total_wand; [eapply Lemmas_commit; exact Hs |]. intros res σ' H. exact H.
Qed.

Lemma Lemmas_spent_called (spent : CardLimits -> string -> Z -> Z) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string (p_cons r_Z p_nil)) r_Z
    (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt")
    (fun st a => (spent st (fst a) (fst (snd a)), st)) ->
  forall t (σ : state) on st card day,
  read r_CardLimits (s_obj σ) on = Some st ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt"))
       (VList [on; vstr card; vbig day])) σ
    (fun res σ' => σ' = σ /\ res = inr (vbig (spent st card day))).
Proof.
  intros C t σ on st card day Hs. rewrite (Lemmas_Model_limits_spent _ C).
  eapply total_wand; [eapply Lemmas_spent; exact Hs |]. intros res σ' H. exact H.
Qed.

(** Each of those members is computed by some function: what a holder's proof takes where its claim does not
    mention the member. *)
Lemma Lemmas_authorise_computed :
  exists authorise : CardLimits -> Payment -> Prop * CardLimits,
    Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
      (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
      (fun st a => authorise st (fst a)).
Proof.
  eexists. eapply computed_ext; [| exact (models_computed _ _ _ _ _ _ Lemmas_authorise_runs)].
  intros st [p []]. cbn [fst]. reflexivity.
Qed.

Lemma Lemmas_post_computed :
  exists post : Ledger -> Payment -> unit * Ledger,
    Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
      (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)).
Proof.
  eexists. eapply computed_ext; [| exact (models_computed _ _ _ _ _ _ Lemmas_post_runs)].
  intros st [p []]. cbn [fst]. reflexivity.
Qed.

Lemma Lemmas_commit_computed :
  exists commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets,
    Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
      (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)).
Proof.
  eexists. eapply computed_ext; [| exact (models_computed _ _ _ _ _ _ Lemmas_commit_runs)].
  intros st [off []]. cbn [fst]. reflexivity.
Qed.

Lemma Lemmas_spent_computed :
  exists spent : CardLimits -> string -> Z -> Z,
    Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string (p_cons r_Z p_nil)) r_Z
      (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt")
      (fun st a => (spent st (fst a) (fst (snd a)), st)).
Proof.
  eexists. eapply computed_ext; [| exact (models_computed _ _ _ _ _ _ Lemmas_spent_runs)].
  intros st [card [day []]]. cbn [fst snd]. reflexivity.
Qed.

Lemma Lemmas_dailyLimit_computed :
  exists dailyLimit : CardLimits -> Z,
    Computes.computed (Conforms.run Code_classes) r_CardLimits p_nil r_Z
      (Member "payments.RecordedLimits" "dailyLimit" "") (fun st a => (dailyLimit st, st)).
Proof. eexists. exact (models_computed _ _ _ _ _ _ Lemmas_dailyLimit_runs). Qed.

(** ** The payment handler: the code, run *)

(** `handle`, by the functions the code of the limits, the ledger and the offsets computes: the payment is
    authorised, posted if it is approved, and its offset committed; whether it is approved is answered. *)
Lemma Lemmas_handle_runs (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  Computes.models (Conforms.run Code_classes) r_PaymentHandler (p_cons r_Payment p_nil) r_prop
    (Member "payments.StreamPaymentHandler" "handle" "payments.Payment:scala.Boolean")
    (fun s a =>
       (fst (authorise (PaymentHandler_limits s) (fst a)),
        PaymentHandler_mk (snd (authorise (PaymentHandler_limits s) (fst a)))
          (ite (fst (authorise (PaymentHandler_limits s) (fst a)))
             (snd (post (PaymentHandler_ledger s) (fst a))) (PaymentHandler_ledger s))
          (snd (commit (PaymentHandler_offsets s) (Payment_offset (fst a)))))).
Proof.
  intros Cauth Cpost Ccommit t σ on args st a (_ & Hs & Hargs). read_args Hargs. rename v into vp.
  read_open Hs. rename Hv0 into Hlim, Hv1 into Hled, Hv2 into Hoff, Hv into Hpay.
  read_ref Hlim. read_ref Hled. read_ref Hoff. pose proof Hpay as Hpayment. read_open Hpayment. read_plain.
  match type of Hpay with _ = Some ?x => set (p := x) in * end.
  cbn [fst snd PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets].
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_called_as Code_table Code_classes t Code_functions (Lemmas_authorise_called _ Cauth); [exact Hlim | exact Hpay |].
  intros res σ1 (b & -> & Hb & Hlim1 & Hframe1).
  pose proof (Hframe1 ["payments.StreamPaymentHandler"; "payments.Payment"] eq_refl) as Hsame1.
  pose proof (Hsame1 _ _ _ Hr (or_introl eq_refl)) as Hr1.
  pose proof (Hsame1 _ _ _ Hr0 (or_intror (or_introl eq_refl))) as Hr01.
  pose proof (kept r_Ledger Hled (Hframe1 (touches r_Ledger) eq_refl)) as Hled1.
  pose proof (kept r_ConsumerOffsets Hoff (Hframe1 (touches r_ConsumerOffsets) eq_refl)) as Hoff1.
  pose proof (kept r_Payment Hpay (Hframe1 (touches r_Payment) eq_refl)) as Hpay1.
  alone_run Code_table. alone_branch.
  - alone_run Code_table.
    alone_called_as Code_table Code_classes t Code_functions (Lemmas_post_called _ Cpost); [exact Hled1 | exact Hpay1 |].
    intros res σ2 (-> & Hled2 & Hframe2).
    pose proof (Hframe2 ["payments.StreamPaymentHandler"; "payments.Payment"] eq_refl) as Hsame2.
    pose proof (Hsame2 _ _ _ Hr1 (or_introl eq_refl)) as Hr2.
    pose proof (Hsame2 _ _ _ Hr01 (or_intror (or_introl eq_refl))) as Hr02.
    pose proof (kept r_CardLimits Hlim1 (Hframe2 (touches r_CardLimits) eq_refl)) as Hlim2.
    pose proof (kept r_ConsumerOffsets Hoff1 (Hframe2 (touches r_ConsumerOffsets) eq_refl)) as Hoff2.
    alone_run Code_table.
    alone_called_as Code_table Code_classes t Code_functions (Lemmas_commit_called _ Ccommit); [exact Hoff2 |].
    intros res σ3 (-> & Hoff3 & Hframe3).
    pose proof (Hframe3 ["payments.StreamPaymentHandler"] eq_refl _ _ _ Hr2 (or_introl eq_refl)) as Hr3.
    pose proof (kept r_CardLimits Hlim2 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_Ledger Hled2 (Hframe3 (touches r_Ledger) eq_refl)) as Hled3.
    alone_run Code_table. alone_end.
    eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb |].
    rewrite ite_true by (apply (proj1 Hb); reflexivity).
    read_close; assumption.
  - alone_run Code_table.
    alone_called_as Code_table Code_classes t Code_functions (Lemmas_commit_called _ Ccommit); [exact Hoff1 |].
    intros res σ3 (-> & Hoff3 & Hframe3).
    pose proof (Hframe3 ["payments.StreamPaymentHandler"] eq_refl _ _ _ Hr1 (or_introl eq_refl)) as Hr3.
    pose proof (kept r_CardLimits Hlim1 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_Ledger Hled1 (Hframe3 (touches r_Ledger) eq_refl)) as Hled3.
    alone_run Code_table. alone_end.
    eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb |].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    read_close; assumption.
Qed.

Lemma Lemmas_Model_handler_handle (handle : PaymentHandler -> Payment -> Prop * PaymentHandler)
    (authorise : CardLimits -> Payment -> Prop * CardLimits) (post : Ledger -> Payment -> unit * Ledger)
    (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_PaymentHandler (p_cons r_Payment p_nil) r_prop
    (Member "payments.StreamPaymentHandler" "handle" "payments.Payment:scala.Boolean")
    (fun st a => handle st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  forall s p, handle s p =
    (fst (authorise (PaymentHandler_limits s) p),
     PaymentHandler_mk (snd (authorise (PaymentHandler_limits s) p))
       (ite (fst (authorise (PaymentHandler_limits s) p)) (snd (post (PaymentHandler_ledger s) p))
          (PaymentHandler_ledger s))
       (snd (commit (PaymentHandler_offsets s) (Payment_offset p)))).
Proof.
  intros H Ca Cp Cc s p. exact (computed_model _ _ _ _ _ _ _ (Lemmas_handle_runs _ _ _ Ca Cp Cc) H eq_refl s (p, tt)).
Qed.

(** ** The eager handler: the code, run *)

(** `handle` of the eager handler: the payment's offset is committed, then the payment is authorised, and posted
    if it is approved; whether it is approved is answered. *)
Lemma Lemmas_eager_runs (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  Computes.models (Conforms.run Code_classes) r_EagerHandler (p_cons r_Payment p_nil) r_prop
    (Member "payments.CommitFirstHandler" "handle" "payments.Payment:scala.Boolean")
    (fun s a =>
       (fst (authorise (EagerHandler_limits s) (fst a)),
        EagerHandler_mk (snd (authorise (EagerHandler_limits s) (fst a)))
          (ite (fst (authorise (EagerHandler_limits s) (fst a)))
             (snd (post (EagerHandler_ledger s) (fst a))) (EagerHandler_ledger s))
          (snd (commit (EagerHandler_offsets s) (Payment_offset (fst a)))))).
Proof.
  intros Cauth Cpost Ccommit t σ on args st a (_ & Hs & Hargs). read_args Hargs. rename v into vp.
  read_open Hs. rename Hv0 into Hlim, Hv1 into Hled, Hv2 into Hoff, Hv into Hpay.
  read_ref Hlim. read_ref Hled. read_ref Hoff. pose proof Hpay as Hpayment. read_open Hpayment. read_plain.
  match type of Hpay with _ = Some ?x => set (p := x) in * end.
  cbn [fst snd EagerHandler_limits EagerHandler_ledger EagerHandler_offsets].
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_called_as Code_table Code_classes t Code_functions (Lemmas_commit_called _ Ccommit); [exact Hoff |].
  intros res σ1 (-> & Hoff1 & Hframe1).
  pose proof (Hframe1 ["payments.CommitFirstHandler"; "payments.Payment"] eq_refl) as Hsame1.
  pose proof (Hsame1 _ _ _ Hr (or_introl eq_refl)) as Hr1.
  pose proof (Hsame1 _ _ _ Hr0 (or_intror (or_introl eq_refl))) as Hr01.
  pose proof (kept r_CardLimits Hlim (Hframe1 (touches r_CardLimits) eq_refl)) as Hlim1.
  pose proof (kept r_Ledger Hled (Hframe1 (touches r_Ledger) eq_refl)) as Hled1.
  pose proof (kept r_Payment Hpay (Hframe1 (touches r_Payment) eq_refl)) as Hpay1.
  alone_run Code_table.
  alone_called_as Code_table Code_classes t Code_functions (Lemmas_authorise_called _ Cauth); [exact Hlim1 | exact Hpay1 |].
  intros res σ2 (b & -> & Hb & Hlim2 & Hframe2).
  pose proof (Hframe2 ["payments.CommitFirstHandler"] eq_refl _ _ _ Hr1 (or_introl eq_refl)) as Hr2.
  pose proof (kept r_Ledger Hled1 (Hframe2 (touches r_Ledger) eq_refl)) as Hled2.
  pose proof (kept r_ConsumerOffsets Hoff1 (Hframe2 (touches r_ConsumerOffsets) eq_refl)) as Hoff2.
  pose proof (kept r_Payment Hpay1 (Hframe2 (touches r_Payment) eq_refl)) as Hpay2.
  alone_run Code_table. alone_branch.
  - alone_run Code_table.
    alone_called_as Code_table Code_classes t Code_functions (Lemmas_post_called _ Cpost); [exact Hled2 | exact Hpay2 |].
    intros res σ3 (-> & Hled3 & Hframe3).
    pose proof (Hframe3 ["payments.CommitFirstHandler"] eq_refl _ _ _ Hr2 (or_introl eq_refl)) as Hr3.
    pose proof (kept r_CardLimits Hlim2 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_ConsumerOffsets Hoff2 (Hframe3 (touches r_ConsumerOffsets) eq_refl)) as Hoff3.
    alone_run Code_table. alone_end.
    eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb |].
    rewrite ite_true by (apply (proj1 Hb); reflexivity).
    read_close; assumption.
  - alone_run Code_table. alone_end.
    eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb |].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    read_close; assumption.
Qed.

Lemma Lemmas_Model_eager_handle (handle : EagerHandler -> Payment -> Prop * EagerHandler)
    (authorise : CardLimits -> Payment -> Prop * CardLimits) (post : Ledger -> Payment -> unit * Ledger)
    (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_EagerHandler (p_cons r_Payment p_nil) r_prop
    (Member "payments.CommitFirstHandler" "handle" "payments.Payment:scala.Boolean")
    (fun st a => handle st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  forall s p, handle s p =
    (fst (authorise (EagerHandler_limits s) p),
     EagerHandler_mk (snd (authorise (EagerHandler_limits s) p))
       (ite (fst (authorise (EagerHandler_limits s) p)) (snd (post (EagerHandler_ledger s) p))
          (EagerHandler_ledger s))
       (snd (commit (EagerHandler_offsets s) (Payment_offset p)))).
Proof.
  intros H Ca Cp Cc s p. exact (computed_model _ _ _ _ _ _ _ (Lemmas_eager_runs _ _ _ Ca Cp Cc) H eq_refl s (p, tt)).
Qed.

(** ** The hasty handler: the code, run *)

Lemma Lemmas_hasty_runs (spent : CardLimits -> string -> Z -> Z) (dailyLimit : CardLimits -> Z)
    (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string (p_cons r_Z p_nil)) r_Z
    (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt")
    (fun st a => (spent st (fst a) (fst (snd a)), st)) ->
  Computes.computed (Conforms.run Code_classes) r_CardLimits p_nil r_Z
    (Member "payments.RecordedLimits" "dailyLimit" "") (fun st a => (dailyLimit st, st)) ->
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  Computes.models (Conforms.run Code_classes) r_HastyHandler (p_cons r_Payment p_nil) r_prop
    (Member "payments.CheckThenActHandler" "handle" "payments.Payment:scala.Boolean")
    (fun s a =>
       let fits := spent (HastyHandler_limits s) (Payment_card (fst a)) (Payment_day (fst a)) +
         Payment_amount (fst a) <= dailyLimit (HastyHandler_limits s) in
       (fits,
        HastyHandler_mk (snd (authorise (HastyHandler_limits s) (fst a)))
          (ite fits (snd (post (HastyHandler_ledger s) (fst a))) (HastyHandler_ledger s))
          (snd (commit (HastyHandler_offsets s) (Payment_offset (fst a)))))).
Proof.
  intros Cspent Climit Cauth Cpost Ccommit t σ on args st a (_ & Hs & Hargs). read_args Hargs. rename v into vp.
  cbv zeta. rewrite (Lemmas_Model_limits_dailyLimit _ Climit).
  read_open Hs. rename Hv0 into Hlim, Hv1 into Hled, Hv2 into Hoff, Hv into Hpay.
  read_ref Hlim. read_ref Hled. read_ref Hoff. pose proof Hpay as Hpayment. read_open Hpayment. read_plain.
  match type of Hpay with _ = Some ?x => set (p := x) in * end.
  pose proof Hlim as Hlimits. read_open Hlimits. read_plain.
  match type of Hlim with _ = Some ?x => set (lim := x) in * end.
  cbn [fst snd HastyHandler_limits HastyHandler_ledger HastyHandler_offsets].
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  alone_called_as Code_table Code_classes t Code_functions (Lemmas_spent_called _ Cspent); [exact Hlim |].
  intros res σ1 [-> ->].
  match goal with H : s_obj _ _ = Some ("payments.CheckThenActHandler", _) |- _ => rename H into Hthis end.
  match goal with H : s_obj _ _ = Some ("payments.Payment", _) |- _ => rename H into Hpaid end.
  alone_run Code_table.
  alone_called_as Code_table Code_classes t Code_functions (Lemmas_authorise_called _ Cauth); [exact Hlim | exact Hpay |].
  intros res σ1 (b & -> & Hb & Hlim1 & Hframe1).
  pose proof (Hframe1 ["payments.CheckThenActHandler"; "payments.Payment"] eq_refl) as Hsame1.
  pose proof (Hsame1 _ _ _ Hthis (or_introl eq_refl)) as Hthis1.
  pose proof (Hsame1 _ _ _ Hpaid (or_intror (or_introl eq_refl))) as Hpaid1.
  pose proof (kept r_Ledger Hled (Hframe1 (touches r_Ledger) eq_refl)) as Hled1.
  pose proof (kept r_ConsumerOffsets Hoff (Hframe1 (touches r_ConsumerOffsets) eq_refl)) as Hoff1.
  pose proof (kept r_Payment Hpay (Hframe1 (touches r_Payment) eq_refl)) as Hpay1.
  alone_run Code_table. alone_branch.
  - alone_run Code_table.
    alone_called_as Code_table Code_classes t Code_functions (Lemmas_post_called _ Cpost); [exact Hled1 | exact Hpay1 |].
    intros res σ2 (-> & Hled2 & Hframe2).
    pose proof (Hframe2 ["payments.CheckThenActHandler"; "payments.Payment"] eq_refl) as Hsame2.
    pose proof (Hsame2 _ _ _ Hthis1 (or_introl eq_refl)) as Hthis2.
    pose proof (Hsame2 _ _ _ Hpaid1 (or_intror (or_introl eq_refl))) as Hpaid2.
    pose proof (kept r_CardLimits Hlim1 (Hframe2 (touches r_CardLimits) eq_refl)) as Hlim2.
    pose proof (kept r_ConsumerOffsets Hoff1 (Hframe2 (touches r_ConsumerOffsets) eq_refl)) as Hoff2.
    alone_run Code_table.
    alone_called_as Code_table Code_classes t Code_functions (Lemmas_commit_called _ Ccommit); [exact Hoff2 |].
    intros res σ3 (-> & Hoff3 & Hframe3).
    pose proof (Hframe3 ["payments.CheckThenActHandler"] eq_refl _ _ _ Hthis2 (or_introl eq_refl)) as Hthis3.
    pose proof (kept r_CardLimits Hlim2 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_Ledger Hled2 (Hframe3 (touches r_Ledger) eq_refl)) as Hled3.
    alone_run Code_table. alone_end.
    eexists. split; [reflexivity |].
    split; [apply read_prop_of; split; [intros _; apply Z.leb_le; exact E | reflexivity] |].
    rewrite ite_true by (apply Z.leb_le; exact E).
    read_close; assumption.
  - alone_run Code_table.
    alone_called_as Code_table Code_classes t Code_functions (Lemmas_commit_called _ Ccommit); [exact Hoff1 |].
    intros res σ3 (-> & Hoff3 & Hframe3).
    pose proof (Hframe3 ["payments.CheckThenActHandler"] eq_refl _ _ _ Hthis1 (or_introl eq_refl)) as Hthis3.
    pose proof (kept r_CardLimits Hlim1 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_Ledger Hled1 (Hframe3 (touches r_Ledger) eq_refl)) as Hled3.
    alone_run Code_table. alone_end.
    eexists. split; [reflexivity |].
    split; [apply read_prop_of; split; [discriminate | intros H; exfalso; revert H; apply Z.lt_nge, Z.leb_gt; exact E] |].
    rewrite ite_false by (apply Z.lt_nge, Z.leb_gt; exact E).
    read_close; assumption.
Qed.

Lemma Lemmas_Model_hasty_handle (handle : HastyHandler -> Payment -> Prop * HastyHandler)
    (spent : CardLimits -> string -> Z -> Z) (dailyLimit : CardLimits -> Z)
    (authorise : CardLimits -> Payment -> Prop * CardLimits) (post : Ledger -> Payment -> unit * Ledger)
    (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_HastyHandler (p_cons r_Payment p_nil) r_prop
    (Member "payments.CheckThenActHandler" "handle" "payments.Payment:scala.Boolean")
    (fun st a => handle st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string (p_cons r_Z p_nil)) r_Z
    (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt")
    (fun st a => (spent st (fst a) (fst (snd a)), st)) ->
  Computes.computed (Conforms.run Code_classes) r_CardLimits p_nil r_Z
    (Member "payments.RecordedLimits" "dailyLimit" "") (fun st a => (dailyLimit st, st)) ->
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  forall s p, handle s p =
    (spent (HastyHandler_limits s) (Payment_card p) (Payment_day p) + Payment_amount p <=
       dailyLimit (HastyHandler_limits s),
     HastyHandler_mk (snd (authorise (HastyHandler_limits s) p))
       (ite (spent (HastyHandler_limits s) (Payment_card p) (Payment_day p) + Payment_amount p <=
               dailyLimit (HastyHandler_limits s))
          (snd (post (HastyHandler_ledger s) p)) (HastyHandler_ledger s))
       (snd (commit (HastyHandler_offsets s) (Payment_offset p)))).
Proof.
  intros H Cs Cd Ca Cp Cc s p.
  exact (computed_model _ _ _ _ _ _ _ (Lemmas_hasty_runs _ _ _ _ _ Cs Cd Ca Cp Cc) H eq_refl s (p, tt)).
Qed.

(** ** The payment handler among other callers

    `handle` calls `authorise`, `post` and `commit` of what it holds: each such call is a step, and other
    callers may have changed the handler's parts before it. What is relied on of their moves (`Rt`) and
    guaranteed of each step (`Gt`) is said over the handler read as typed values. *)

(** `handle` gone through among others: where each step is guaranteed from what the others' moves before it
    are relied on to be, the method runs to its end, each step guaranteed. The premise follows the code: the
    payment is authorised; if approved it is posted; its offset is committed. *)
Lemma Lemmas_handle_goes (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets)
    (Rt Gt : PaymentHandler -> PaymentHandler -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  forall (s0 : PaymentHandler) (p : Payment),
  (forall s1, Rt s0 s1 ->
     let a1 := PaymentHandler_mk (snd (authorise (PaymentHandler_limits s1) p)) (PaymentHandler_ledger s1)
                 (PaymentHandler_offsets s1) in
     Gt s1 a1 /\
     (fst (authorise (PaymentHandler_limits s1) p) -> forall s2, Rt a1 s2 ->
        let a2 := PaymentHandler_mk (PaymentHandler_limits s2) (snd (post (PaymentHandler_ledger s2) p))
                    (PaymentHandler_offsets s2) in
        Gt s2 a2 /\
        forall s3, Rt a2 s3 ->
          Gt s3 (PaymentHandler_mk (PaymentHandler_limits s3) (PaymentHandler_ledger s3)
                   (snd (commit (PaymentHandler_offsets s3) (Payment_offset p))))) /\
     (~ fst (authorise (PaymentHandler_limits s1) p) -> forall s3, Rt a1 s3 ->
        Gt s3 (PaymentHandler_mk (PaymentHandler_limits s3) (PaymentHandler_ledger s3)
                 (snd (commit (PaymentHandler_offsets s3) (Payment_offset p)))))) ->
  forall t (σ : state) on args,
  Computes.called r_PaymentHandler (p_cons r_Payment p_nil) r_prop t σ on args s0 (p, tt) ->
  total (Conforms.run Code_classes) t
    (others := stepping
       (calls_of Code_table
       [Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean";
        Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit";
        Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit"])
       (relies r_PaymentHandler (p_cons r_Payment p_nil) r_prop (vals Code_table) t on args (p, tt) Rt)
       (guarantees r_PaymentHandler on Gt))
    (Conforms.run Code_classes
       (Method (Member "payments.StreamPaymentHandler" "handle" "payments.Payment:scala.Boolean"))
       (VList (on :: args))) σ
    (fun r σ' => exists v res st', r = inr v /\ gave r_PaymentHandler r_prop σ' on v res st').
Proof.
  intros Cauth Cpost Ccommit s0 p VC t σ on args (_ & Hs & Hargs). pose proof Hs as Hs0.
  pose proof Hargs as Hargs0. read_args Hargs. rename v into vp.
  read_open Hs. rename Hv0 into Hlim, Hv1 into Hled, Hv2 into Hoff, Hv into Hpay.
  read_ref Hlim. read_ref Hled. read_ref Hoff. pose proof Hpay as Hpayment. read_open Hpayment. read_plain.
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table.
  match type of Hpay with _ = Some ?x => set (p := x) in * end.
  among_moved Hs0.
  match type of Hleft with _ = Some (PaymentHandler_mk ?a ?b ?c) => rename a into lim1, b into led1, c into off1 end.
  destruct (VC _ Hrelied) as (HG1 & VCyes & VCno). clear VC.
  cbn [PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets] in *.
  among_called_as Code_table Code_classes t Code_functions (Lemmas_authorise_called _ Cauth);
    [eassumption | eassumption |].
  intros res σ1 (b & -> & Hb & Hlim1 & Hframe1).
  match goal with H : read r_Ledger (s_obj σ0) _ = _ |- _ =>
    pose proof (kept r_Ledger H (Hframe1 (touches r_Ledger) eq_refl)) as Hled1 end.
  match goal with H : read r_ConsumerOffsets (s_obj σ0) _ = _ |- _ =>
    pose proof (kept r_ConsumerOffsets H (Hframe1 (touches r_ConsumerOffsets) eq_refl)) as Hoff1 end.
  match goal with H : read r_Payment (s_obj σ0) _ = _ |- _ =>
    pose proof (kept r_Payment H (Hframe1 (touches r_Payment) eq_refl)) as Hpay1 end.
  alone_untouched Hframe1.
  match type of Hs0 with read _ _ ?this = _ =>
    assert (read r_PaymentHandler (s_obj σ1) this = Some (PaymentHandler_mk (snd (authorise lim1 p)) led1 off1))
      as Hafter1 by (read_close; eassumption) end.
  split; [among_guarantee; eauto 8 |].
  alone_run Code_table. alone_branch.
  - alone_run Code_table.
    among_moved Hafter1.
    match type of Hleft0 with _ = Some (PaymentHandler_mk ?a ?b ?c) => rename a into lim2, b into led2, c into off2 end.
    destruct (VCyes (proj1 Hb eq_refl) _ Hrelied0) as (HG2 & VC3). clear VCyes VCno.
    cbn [PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets] in *.
    among_called_as Code_table Code_classes t Code_functions (Lemmas_post_called _ Cpost);
      [eassumption | eassumption |].
    intros res σ3 (-> & Hled3 & Hframe3).
    match goal with H : read r_CardLimits (s_obj σ2) _ = _ |- _ =>
      pose proof (kept r_CardLimits H (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3 end.
    match goal with H : read r_ConsumerOffsets (s_obj σ2) _ = _ |- _ =>
      pose proof (kept r_ConsumerOffsets H (Hframe3 (touches r_ConsumerOffsets) eq_refl)) as Hoff3 end.
    alone_untouched Hframe3.
    match type of Hs0 with read _ _ ?this = _ =>
      assert (read r_PaymentHandler (s_obj σ3) this = Some (PaymentHandler_mk lim2 (snd (post led2 p)) off2))
        as Hafter2 by (read_close; eassumption) end.
    split; [among_guarantee; eauto 8 |].
    alone_run Code_table.
    among_moved Hafter2.
    match type of Hleft1 with _ = Some (PaymentHandler_mk ?a ?b ?c) => rename a into lim3, b into led3, c into off3 end.
    pose proof (VC3 _ Hrelied1) as HG3. clear VC3.
    cbn [PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets] in *.
    among_called_as Code_table Code_classes t Code_functions (Lemmas_commit_called _ Ccommit); [eassumption |].
    intros res σ5 (-> & Hoff5 & Hframe5).
    match goal with H : read r_CardLimits (s_obj σ4) _ = _ |- _ =>
      pose proof (kept r_CardLimits H (Hframe5 (touches r_CardLimits) eq_refl)) as Hlim5 end.
    match goal with H : read r_Ledger (s_obj σ4) _ = _ |- _ =>
      pose proof (kept r_Ledger H (Hframe5 (touches r_Ledger) eq_refl)) as Hled5 end.
    alone_untouched Hframe5.
    match type of Hs0 with read _ _ ?this = _ =>
      assert (read r_PaymentHandler (s_obj σ5) this =
        Some (PaymentHandler_mk lim3 led3 (snd (commit off3 (Payment_offset p))))) as Hafter3
        by (read_close; eassumption) end.
    split; [among_guarantee; eauto 8 |].
    alone_run Code_table. alone_end.
    eexists _, _, _. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hafter3].
  - alone_run Code_table.
    assert (~ fst (authorise lim1 p)) as Hno by (intros D; apply (proj2 Hb) in D; discriminate).
    pose proof (VCno Hno) as VC3. clear VCyes VCno.
    among_moved Hafter1.
    match type of Hleft0 with _ = Some (PaymentHandler_mk ?a ?b ?c) => rename a into lim3, b into led3, c into off3 end.
    pose proof (VC3 _ Hrelied0) as HG3. clear VC3.
    cbn [PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets] in *.
    among_called_as Code_table Code_classes t Code_functions (Lemmas_commit_called _ Ccommit); [eassumption |].
    intros res σ3 (-> & Hoff5 & Hframe5).
    match goal with H : read r_CardLimits (s_obj σ2) _ = _ |- _ =>
      pose proof (kept r_CardLimits H (Hframe5 (touches r_CardLimits) eq_refl)) as Hlim5 end.
    match goal with H : read r_Ledger (s_obj σ2) _ = _ |- _ =>
      pose proof (kept r_Ledger H (Hframe5 (touches r_Ledger) eq_refl)) as Hled5 end.
    alone_untouched Hframe5.
    match type of Hs0 with read _ _ ?this = _ =>
      assert (read r_PaymentHandler (s_obj σ3) this =
        Some (PaymentHandler_mk lim3 led3 (snd (commit off3 (Payment_offset p))))) as Hafter3
        by (read_close; eassumption) end.
    split; [among_guarantee; eauto 8 |].
    alone_run Code_table. alone_end.
    eexists _, _, _. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hafter3].
Qed.

(** In every run of `handle` among others in which each of the others' moves is one relied on, each step is one
    guaranteed. *)
Lemma Lemmas_handle_among (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets)
    (Rt Gt : PaymentHandler -> PaymentHandler -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_Payment p_nil) r_prop
    (Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean")
    (fun st a => authorise st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_Ledger (p_cons r_Payment p_nil) r_unit
    (Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit") (fun st a => post st (fst a)) ->
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  forall (s0 : PaymentHandler) (p : Payment),
  (forall s1, Rt s0 s1 ->
     let a1 := PaymentHandler_mk (snd (authorise (PaymentHandler_limits s1) p)) (PaymentHandler_ledger s1)
                 (PaymentHandler_offsets s1) in
     Gt s1 a1 /\
     (fst (authorise (PaymentHandler_limits s1) p) -> forall s2, Rt a1 s2 ->
        let a2 := PaymentHandler_mk (PaymentHandler_limits s2) (snd (post (PaymentHandler_ledger s2) p))
                    (PaymentHandler_offsets s2) in
        Gt s2 a2 /\
        forall s3, Rt a2 s3 ->
          Gt s3 (PaymentHandler_mk (PaymentHandler_limits s3) (PaymentHandler_ledger s3)
                   (snd (commit (PaymentHandler_offsets s3) (Payment_offset p))))) /\
     (~ fst (authorise (PaymentHandler_limits s1) p) -> forall s3, Rt a1 s3 ->
        Gt s3 (PaymentHandler_mk (PaymentHandler_limits s3) (PaymentHandler_ledger s3)
                 (snd (commit (PaymentHandler_offsets s3) (Payment_offset p)))))) ->
  Computes.among_all (Conforms.run Code_classes) r_PaymentHandler (p_cons r_Payment p_nil) r_prop
    (Member "payments.StreamPaymentHandler" "handle" "payments.Payment:scala.Boolean")
    (calls_of Code_table
    [Member "payments.RecordedLimits" "authorise" "payments.Payment:scala.Boolean";
     Member "payments.PostingLedger" "post" "payments.Payment:scala.Unit";
     Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit"])
    (vals Code_table) s0 (p, tt)
    (fun x => (forall m, In m (snd (snd x)) -> Rt (fst m) (snd m)) ->
          forall m, In m (fst (snd x)) -> Gt (fst m) (snd m)).
Proof.
  intros Cauth Cpost Ccommit s0 p VC. apply among_rg; [reflexivity | |].
  - intros t σ on args Hc.
    apply (Lemmas_handle_goes authorise post commit (fun _ _ => True) (fun _ _ => True) Cauth Cpost Ccommit s0 p);
      [| exact Hc]. cbv zeta. tauto.
  - intros t σ on args Hc. eapply total_wand;
      [exact (Lemmas_handle_goes authorise post commit Rt Gt Cauth Cpost Ccommit s0 p VC t σ on args Hc) |].
    auto.
Qed.
