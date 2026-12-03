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

Lemma Lemmas_Model_rates_least (least : Rating -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Rating p_nil r_Z
    (Member "frflow.eval.prices.Rates$.ListedRates" "least" "") (fun st a => (least st, st)) ->
  forall s, least s = Rating_least s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_least_runs H eq_refl s tt)). Qed.

(** `fee`, of a parcel: nothing if it is collected, the fee if it is posted, the fee and the surcharge if a
    courier brings it. The match compares the parcel's delivery with the object the enum's module holds for
    `Collected`, by the `equals` of the delivery's class, then tests its class. Nothing is changed. *)
Lemma Lemmas_fee t (σ : state) on vp st p :
  cases_made e_Delivery (s_obj σ) ->
  read r_Rating (s_obj σ) on = Some st -> read r_Parcel (s_obj σ) vp = Some p ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member "frflow.eval.prices.Rates$.ListedRates" "fee"
          "frflow.eval.prices.Rates$.Parcel:scala.math.BigInt")) (VList [on; vp])) σ
    (fun r σ' =>
       r = inr (vbig (match Parcel_delivery p with
                      | Delivery_Collected => 0
                      | Delivery_Posted fee => fee
                      | Delivery_Courier fee surcharge => fee + surcharge
                      end)) /\ σ' = σ).
Proof.
  intros Hcased Hs Hp. read_ref Hs. read_open Hp. cased_open Hcased e_Delivery. read_enum Hv; read_plain;
    alone_enter Code_table Code_classes t Code_functions; alone_run Code_table.
  - alone_end. split; reflexivity.
  - alone_compare Code_table Code_classes t Code_functions. alone_run Code_table. alone_compared.
    alone_run Code_table. alone_into Code_table Code_classes t Code_functions. alone_run Code_table. alone_end.
    alone_run Code_table. alone_into Code_table Code_classes t Code_functions. alone_run Code_table. alone_end.
    alone_run Code_table. alone_end. split; reflexivity.
  - alone_compare Code_table Code_classes t Code_functions. alone_run Code_table. alone_compared.
    alone_run Code_table. alone_end. split; reflexivity.
Qed.

Lemma Lemmas_fee_runs :
  Computes.models (Conforms.run Code_classes) r_Rating (p_cons r_Parcel p_nil) r_Z
    (Member "frflow.eval.prices.Rates$.ListedRates" "fee" "frflow.eval.prices.Rates$.Parcel:scala.math.BigInt")
    (fun s a =>
       (match Parcel_delivery (fst a) with
        | Delivery_Collected => 0
        | Delivery_Posted fee => fee
        | Delivery_Courier fee surcharge => fee + surcharge
        end, s)).
Proof.
  intros t σ on args st a ((_ & Hcased) & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_fee; [exact (Hcased e_Delivery ltac:(lazy; tauto)) | exact Hs | exact Hv] |].
  intros r σ' [-> ->]. eexists. split; [reflexivity |]. split; [reflexivity | exact Hs].
Qed.

Lemma Lemmas_Model_rates_fee (fee : Rating -> Parcel -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Rating (p_cons r_Parcel p_nil) r_Z
    (Member "frflow.eval.prices.Rates$.ListedRates" "fee" "frflow.eval.prices.Rates$.Parcel:scala.math.BigInt")
    (fun st a => (fee st (fst a), st)) ->
  forall s p, fee s p = match Parcel_delivery p with
                        | Delivery_Collected => 0
                        | Delivery_Posted fee => fee
                        | Delivery_Courier fee surcharge => fee + surcharge
                        end.
Proof. intros H s p. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_fee_runs H eq_refl s (p, tt))). Qed.

Lemma Lemmas_charge_runs :
  Computes.models (Conforms.run Code_classes) r_Rating (p_cons r_Parcel p_nil) r_Z
    (Member "frflow.eval.prices.Rates$.ListedRates" "charge" "frflow.eval.prices.Rates$.Parcel:scala.math.BigInt")
    (fun s a =>
       let fee := match Parcel_delivery (fst a) with
                  | Delivery_Collected => 0
                  | Delivery_Posted fee => fee
                  | Delivery_Courier fee surcharge => fee + surcharge
                  end in
       (match Parcel_voucher (fst a) with
        | Some worth => if Z.ltb (fee - worth) (Rating_least s) then Rating_least s else fee - worth
        | None => fee
        end, s)).
Proof.
  intros t σ on args st a ((_ & Hcased) & Hs & Hargs). read_args Hargs. rename v into vp.
  pose proof (Hcased e_Delivery ltac:(lazy; tauto)) as Hd. pose proof Hs as Hst. pose proof Hv as Hpar.
  read_open Hs. read_open Hv. apply read_option_inv in Hv2. destruct o as [worth |].
  - destruct Hv2 as (x & -> & Hx). read_plain.
    alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
    alone_called Lemmas_fee; [exact Hd | exact Hst | exact Hpar |]. intros res σ1 [-> ->]. alone_run Code_table.
    alone_branch; alone_run Code_table.
    + alone_end. eexists. split; [reflexivity |]. split; [| exact Hst]. cbn. rewrite E. reflexivity.
    + alone_called Lemmas_fee; [exact Hd | exact Hst | exact Hpar |]. intros res σ1 [-> ->]. alone_run Code_table.
      alone_end. eexists. split; [reflexivity |]. split; [| exact Hst]. cbn. rewrite E. reflexivity.
  - subst v1. alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
    alone_called Lemmas_fee; [exact Hd | exact Hst | exact Hpar |]. intros res σ1 [-> ->]. alone_run Code_table.
    alone_end. eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

Lemma Lemmas_Model_rates_charge (charge : Rating -> Parcel -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Rating (p_cons r_Parcel p_nil) r_Z
    (Member "frflow.eval.prices.Rates$.ListedRates" "charge" "frflow.eval.prices.Rates$.Parcel:scala.math.BigInt")
    (fun st a => (charge st (fst a), st)) ->
  forall s p,
    charge s p =
    match Parcel_voucher p with
    | Some worth =>
        if Z.ltb (match Parcel_delivery p with
                  | Delivery_Collected => 0
                  | Delivery_Posted fee => fee
                  | Delivery_Courier fee surcharge => fee + surcharge
                  end - worth) (Rating_least s)
        then Rating_least s
        else match Parcel_delivery p with
             | Delivery_Collected => 0
             | Delivery_Posted fee => fee
             | Delivery_Courier fee surcharge => fee + surcharge
             end - worth
    | None => match Parcel_delivery p with
              | Delivery_Collected => 0
              | Delivery_Posted fee => fee
              | Delivery_Courier fee surcharge => fee + surcharge
              end
    end.
Proof. intros H s p. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_charge_runs H eq_refl s (p, tt))). Qed.

(** `brought`, of a parcel: whether it is anything but collected. The match compares the parcel's delivery
    with the object the enum's module holds for `Collected`. Nothing is changed. *)
Lemma Lemmas_brought_runs :
  Computes.models (Conforms.run Code_classes) r_Rating (p_cons r_Parcel p_nil) r_prop
    (Member "frflow.eval.prices.Rates$.ListedRates" "brought" "frflow.eval.prices.Rates$.Parcel:scala.Boolean")
    (fun s a => (match Parcel_delivery (fst a) with Delivery_Collected => False | _ => True end, s)).
Proof.
  intros t σ on args st a ((_ & Hcased) & Hs & Hargs). read_args Hargs. rename Hv into Hp.
  pose proof (Hcased e_Delivery ltac:(lazy; tauto)) as Hd. pose proof Hs as Hst.
  read_ref Hs. read_open Hp. cased_open Hd e_Delivery. read_enum Hv; read_plain;
    alone_enter Code_table Code_classes t Code_functions; alone_run Code_table.
  - alone_end. eexists. split; [reflexivity |]. split; [| exact Hst].
    apply read_prop_of. cbn. split; [discriminate | intros []].
  - alone_compare Code_table Code_classes t Code_functions. alone_run Code_table. alone_compared.
    alone_run Code_table. alone_end. eexists. split; [reflexivity |]. split; [| exact Hst].
    apply read_prop_of. cbn. tauto.
  - alone_compare Code_table Code_classes t Code_functions. alone_run Code_table. alone_compared.
    alone_run Code_table. alone_end. eexists. split; [reflexivity |]. split; [| exact Hst].
    apply read_prop_of. cbn. tauto.
Qed.

Lemma Lemmas_Model_rates_brought (brought : Rating -> Parcel -> Prop) :
  Computes.computed (Conforms.run Code_classes) r_Rating (p_cons r_Parcel p_nil) r_prop
    (Member "frflow.eval.prices.Rates$.ListedRates" "brought" "frflow.eval.prices.Rates$.Parcel:scala.Boolean")
    (fun st a => (brought st (fst a), st)) ->
  forall s p, brought s p = match Parcel_delivery p with Delivery_Collected => False | _ => True end.
Proof. intros H s p. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_brought_runs H eq_refl s (p, tt))). Qed.

(** `Delivery`'s module, named for the first time by a thread alone, from the state a run starts in (its
    object with the fields its class gives it, `Run.state0`): its initialiser makes the case `Collected` and
    the module holds it, as `e_Delivery` says. *)
Lemma Lemmas_Delivery_made t (σ : state) :
  s_obj σ 1 = Some ("frflow.eval.prices.Rates$.Delivery$",
                    Meaning.fields_of Code_table "frflow.eval.prices.Rates$.Delivery$") ->
  total (Conforms.run Code_classes) t (Meaning.module_obj Code_table "frflow.eval.prices.Rates$.Delivery$") σ
    (fun r σ' => r = Ok (vref "frflow.eval.prices.Rates$.Delivery$" 1) /\ cases_made e_Delivery (s_obj σ')).
Proof.
  intros Hm. unfold Meaning.module_obj.
  replace (Meaning.fields_of Code_table "frflow.eval.prices.Rates$.Delivery$")
    with [("Collected", VObj Null : val)] in Hm by (vm_compute; reflexivity).
  replace (module_at Code_table "frflow.eval.prices.Rates$.Delivery$") with (Some 1%nat)
    by (vm_compute; reflexivity).
  replace (needs_init Code_table "frflow.eval.prices.Rates$.Delivery$") with true by (vm_compute; reflexivity).
  unfold Meaning.module_init, obind, oop. cbn [pbind].
  (* The thread holds the initialisation, and runs the initialiser. *)
  eapply alone_entering; [exact Hm | reflexivity | reflexivity |]. cbn [pbind].
  pose proof (set_obj_same σ 1 ("frflow.eval.prices.Rates$.Delivery$",
    with_field [("Collected", VObj Null)] (entered init_field) (VTid t))) as Hm1.
  apply alone_call, total_bind.
  eapply (alone_init Code_table Code_classes t Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run Code_table.
  (* The initialiser names the module it initialises: to the thread it is as good as initialised. *)
  eapply alone_reentered; [exact Hm1 | reflexivity | reflexivity |]. cbn [pbind]. alone_run Code_table.
  (* `$new` makes the case's object, of a class written in it; its initialisers run. *)
  alone_into Code_table Code_classes t Code_functions. alone_run Code_table.
  alone_op. apply alone_fresh. intros r σ2 Hnone Hput. pose proof (proj1 Hput) as Hr. cbn [pbind].
  assert (r <> 1%nat) as Hne by (intros ->; rewrite set_obj_same in Hnone; discriminate Hnone).
  pose proof (eq_trans (proj2 Hput 1%nat ltac:(congruence)) Hm1) as Hm2.
  apply alone_call, total_bind.
  eapply (alone_init_among Code_table Code_classes t Code_functions eq_refl);
    [reflexivity | reflexivity | exact Hr | reflexivity |].
  alone_run Code_table. apply alone_call, total_bind.
  eapply (alone_init_among Code_table Code_classes t Code_functions eq_refl);
    [reflexivity | reflexivity | exact Hr | reflexivity |].
  alone_run Code_table. alone_made. alone_run Code_table. alone_made. alone_run Code_table.
  apply total_ret. cbn [pbind]. alone_run Code_table.
  (* The module's field is assigned the object, and the module is initialised. *)
  unfold Prims.set_field, Meaning.set_field.
  replace (Meaning.volatile Code_table "frflow.eval.prices.Rates$.Delivery$" "Collected") with false
    by (vm_compute; reflexivity).
  unfold obind, oop. cbn [pbind].
  eapply alone_mark; [exact Hm2 | reflexivity |]. cbn [pbind].
  eapply alone_set; [apply set_obj_same | left; reflexivity |]. cbn [pbind].
  alone_run Code_table. apply total_ret. cbn [pbind].
  eapply alone_set; [apply set_obj_same | right; reflexivity |]. cbn [pbind].
  apply total_ret. split; [reflexivity |].
  eexists. split; [apply set_obj_same |]. split; [reflexivity |]. split.
  - intros n [<- | []]. exists r. eexists. split; [reflexivity |].
    rewrite !set_obj_other by exact Hne. exact Hr.
  - intros n n' v [<- | []] [<- | []] _ _. reflexivity.
Qed.
