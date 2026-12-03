Require Export FrFlowGen.Payments.Readings.
Require Export FrFlowGen.Payments.Code.
Require Import FrFlowGen.Payments.Code.Functions.
Require Import FrFlow.Rules.Sequential.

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

(** `commit` moves the committed offset one past the offset given, where it is at it. *)
Lemma Lemmas_commit_runs :
  Computes.models (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit")
    (fun s a => (tt, ite (ConsumerOffsets_committed s = fst a) (ConsumerOffsets_mk (fst a + 1)) s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter Code_table Code_classes t Code_functions.
  alone_run Code_table. alone_branch; alone_run Code_table.
  - alone_assign Code_table Code_classes t. alone_run Code_table. alone_end.
    apply Z.eqb_eq in E. subst z0. eexists. split; [reflexivity |]. split; [reflexivity |].
    cbn [fst snd ConsumerOffsets_committed]. rewrite ite_true by reflexivity. read_close.
  - alone_end. apply Z.eqb_neq in E. eexists. split; [reflexivity |]. split; [reflexivity |].
    cbn [fst snd ConsumerOffsets_committed]. rewrite ite_false by exact E. exact Hst.
Qed.

Lemma Lemmas_committed_is (committed : ConsumerOffsets -> Z) :
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets p_nil r_Z
    (Member "payments.CommittedOffset" "committed" "") (fun st a => (committed st, st)) ->
  forall s, committed s = ConsumerOffsets_committed s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_committed_runs H s tt)). Qed.

Lemma Lemmas_commit_is (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed (Conforms.run Code_classes) r_ConsumerOffsets (p_cons r_Z p_nil) r_unit
    (Member "payments.CommittedOffset" "commit" "scala.math.BigInt:scala.Unit") (fun st a => commit st (fst a)) ->
  forall s off, commit s off = (tt, ite (ConsumerOffsets_committed s = off) (ConsumerOffsets_mk (off + 1)) s).
Proof. intros H s off. exact (computed_model _ _ _ _ _ _ _ Lemmas_commit_runs H s (off, tt)). Qed.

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
    spend that day, the decision put last; then what is decided of the payment is answered. *)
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
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. rename v into vp. pose proof Hs as Hst.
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
    alone_run Code_table. alone_end. subst spent.
    eexists. split; [reflexivity |]. cbv zeta.
    cbn [fst snd CardLimits_decisions CardLimits_dailyLimit Payment_id_ Payment_card Payment_day Payment_amount].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    split; [apply read_prop_of; exact Hb2 | exact Hst0].
  - assert (b = true) as -> by (destruct b; [reflexivity | discriminate]).
    alone_run Code_table.
    alone_called Lemmas_approved; [exact Hst |]. intros res σ3 (-> & b2 & -> & Hb2).
    alone_run Code_table. alone_end.
    eexists. split; [reflexivity |]. cbv zeta.
    cbn [fst snd CardLimits_decisions CardLimits_dailyLimit Payment_id_ Payment_card Payment_day Payment_amount].
    rewrite ite_true by (apply (proj1 Hb); reflexivity).
    split; [apply read_prop_of; exact Hb2 | exact Hst].
Qed.

Lemma Lemmas_decided_is (decided : CardLimits -> string -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string p_nil) r_prop
    (Member "payments.RecordedLimits" "decided" "java.lang.String:scala.Boolean")
    (fun st a => (decided st (fst a), st)) ->
  forall s id, decided s id = exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = id.
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_decided_runs H s (id, tt))). Qed.

Lemma Lemmas_approved_is (approved : CardLimits -> string -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string p_nil) r_prop
    (Member "payments.RecordedLimits" "approved" "java.lang.String:scala.Boolean")
    (fun st a => (approved st (fst a), st)) ->
  forall s id, approved s id =
    exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = id /\ Decision_approved d.
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_approved_runs H s (id, tt))). Qed.

Lemma Lemmas_spent_is (spent : CardLimits -> string -> Z -> Z) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits (p_cons r_string (p_cons r_Z p_nil)) r_Z
    (Member "payments.RecordedLimits" "spent" "java.lang.String,scala.math.BigInt:scala.math.BigInt")
    (fun st a => (spent st (fst a) (fst (snd a)), st)) ->
  forall s card day, spent s card day =
    List_foldl (fun sum d => sum + Decision_amount d) 0
      (List_filter (fun d => Decision_approved d /\ Decision_card d = card /\ Decision_day d = day)
         (CardLimits_decisions s)).
Proof.
  intros H s card day. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_spent_runs H s (card, (day, tt)))).
Qed.

Lemma Lemmas_dailyLimit_is (dailyLimit : CardLimits -> Z) :
  Computes.computed (Conforms.run Code_classes) r_CardLimits p_nil r_Z
    (Member "payments.RecordedLimits" "dailyLimit" "") (fun st a => (dailyLimit st, st)) ->
  forall s, dailyLimit s = CardLimits_dailyLimit s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_dailyLimit_runs H s tt)). Qed.

Lemma Lemmas_authorise_is (authorise : CardLimits -> Payment -> Prop * CardLimits) :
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
Proof. intros H s p. exact (computed_model _ _ _ _ _ _ _ Lemmas_authorise_runs H s (p, tt)). Qed.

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
  intros H s p. rewrite (Lemmas_authorise_is _ H). cbv zeta.
  destruct (classic (exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p))
    as [was | wasnt].
  - left. split; [exact was |]. rewrite (ite_true _ _ _ was). reflexivity.
  - right. split; [exact wasnt |]. rewrite (ite_false _ _ _ wasnt).
    refine (ex_intro _ (Decision_mk _ _ _ _ _) _). cbn [Decision_id_ Decision_card Decision_day Decision_amount
      Decision_approved CardLimits_decisions CardLimits_dailyLimit].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply iff_refl | reflexivity].
Qed.
