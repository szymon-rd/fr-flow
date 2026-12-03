Require Export FrFlowGen.Ringing.Readings.
Require Export FrFlowGen.Ringing.Code.
Require Import FrFlowGen.Ringing.Code.Functions.
Require Import FrFlow.Rules.Sequential.

(** `price`, called on a flat price list as the list it is or as a price list: the item's net price and the tax. *)
Lemma Lemmas_price thread (before : state) owner receiver vi st i :
  In owner [FlatPricing.class; Pricing.class] ->
  read r_Pricing (s_obj before) receiver = Some st -> read r_Item (s_obj before) vi = Some i ->
  total Code_run thread
    (Code_run
       (Method (Member owner "price" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")) (VList [receiver; vi])) before
    (fun r after => after = before /\ r = inr (vbig (Item_net i + Pricing_tax st))).
Proof.
  intros Ho Hs Hi. read_open Hs. read_open Hi. read_plain.
  destruct Ho as [<- | [<- | []]]; alone_enter; alone_run;
    alone_end; split; reflexivity.
Qed.

Lemma Lemmas_price_runs :
  Computes.models Code_pricing_price
    (fun state arguments => (Item_net (fst arguments) + Pricing_tax state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_price; [left; reflexivity | exact Hs | exact Hv] |].
  intros r after [-> ->]. eexists. split; [reflexivity |]. split; [reflexivity | exact Hs].
Qed.

(** `tax` is what the object holds as it. *)
Lemma Lemmas_tax_runs :
  Computes.models Code_pricing_tax (fun state arguments => (Pricing_tax state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field.
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hst].
Qed.

(** `due`: the total the basket holds. *)
Lemma Lemmas_due_runs :
  Computes.models Code_basket_due (fun state arguments => (Basket_total state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter. alone_run. alone_end.
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

(** `add`, called on a priced basket as the basket it is or as a basket: the item's price by the price list the
    basket holds is added to its total, which is given. Every object of another class is as it was. *)
Lemma Lemmas_add thread (before : state) owner receiver vi st i :
  In owner [PricedBasket.class; Basket.class] ->
  read r_Basket (s_obj before) receiver = Some st -> read r_Item (s_obj before) vi = Some i ->
  total Code_run thread
    (Code_run
       (Method (Member owner "add" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")) (VList [receiver; vi])) before
    (fun r after => r = inr (vbig (Basket_total st + (Item_net i + Pricing_tax (Basket_pricing st)))) /\
       read r_Basket (s_obj after) receiver =
         Some (Basket_mk (Basket_pricing st) (Basket_total st + (Item_net i + Pricing_tax (Basket_pricing st)))) /\
       agree [BasketCounter.class; Item.class] (s_obj before) (s_obj after)).
Proof.
  intros Ho Hs Hi. pose proof Hs as Hst. read_open Hs. read_plain.
  destruct Ho as [<- | [<- | []]]; alone_enter; alone_run;
    (alone_called Lemmas_price; [right; left; reflexivity | exact Hv | exact Hi |]); intros outcome state1 [-> ->];
    alone_run; alone_assign; alone_run; alone_end;
    (split; [reflexivity |]); cbn [Basket_total Basket_pricing];
    (split; [read_close | eapply put_agree; [exact Hr | reflexivity | exact Hput]]);
    exact (read_put r_Pricing _ _ _ _ _ _ _ _ Hr Hput eq_refl Hv).
Qed.

Lemma Lemmas_add_runs :
  Computes.models Code_basket_add
    (fun state arguments => (Basket_total state + (Item_net (fst arguments) + Pricing_tax (Basket_pricing state)),
       Basket_mk (Basket_pricing state) (Basket_total state + (Item_net (fst arguments) + Pricing_tax (Basket_pricing state))))).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_add; [left; reflexivity | exact Hs | exact Hv] |].
  intros r after (-> & Hafter & _). eexists. split; [reflexivity |]. split; [reflexivity | exact Hafter].
Qed.

(** ** What each member is *)

Lemma Lemmas_Model_pricing_price (price : Pricing -> Item -> Z) :
  Computes.computed Code_pricing_price
    (fun state arguments => (price state (fst arguments), state)) ->
  forall s i, price s i = Item_net i + Pricing_tax s.
Proof. intros H s i. exact (f_equal fst (computed_model _ _ _ Lemmas_price_runs H eq_refl s (i, tt))). Qed.

Lemma Lemmas_Model_pricing_tax (tax : Pricing -> Z) :
  Computes.computed Code_pricing_tax (fun state arguments => (tax state, state)) ->
  forall s, tax s = Pricing_tax s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_tax_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_basket_due (due : Basket -> Z) :
  Computes.computed Code_basket_due (fun state arguments => (due state, state)) ->
  forall s, due s = Basket_total s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_due_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_basket_add (add : Basket -> Item -> Z * Basket) :
  Computes.computed Code_basket_add
    (fun state arguments => add state (fst arguments)) ->
  forall s i, add s i = (Basket_total s + (Item_net i + Pricing_tax (Basket_pricing s)),
    Basket_mk (Basket_pricing s) (Basket_total s + (Item_net i + Pricing_tax (Basket_pricing s)))).
Proof. intros H s i. exact (computed_model _ _ _ Lemmas_add_runs H eq_refl s (i, tt)). Qed.

(** ** The counter *)

(** `count`: what the counter has rung. *)
Lemma Lemmas_count_runs :
  Computes.models Code_counter_count (fun state arguments => (Counter_rung state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter. alone_run. alone_end.
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

(** `ring`: the item is added to the basket the counter holds, one more is rung, and what the basket then has due
    is given. *)
Lemma Lemmas_ring_runs :
  Computes.models Code_counter_ring
    (fun state arguments =>
       (Basket_total (Counter_basket state) + (Item_net (fst arguments) + Pricing_tax (Basket_pricing (Counter_basket state))),
        Counter_mk (Basket_mk (Basket_pricing (Counter_basket state)) (Basket_total (Counter_basket state) +
          (Item_net (fst arguments) + Pricing_tax (Basket_pricing (Counter_basket state))))) (Counter_rung state + 1))).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. rename v into vi. rename Hv into Hi.
  pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter. alone_run.
  alone_called Lemmas_add; [right; left; reflexivity | exact Hv | exact Hi |]. intros outcome state1 (-> & Hafter & Hkept).
  pose proof (Hkept _ _ _ Hr (or_introl eq_refl)) as Hr1.
  alone_run. alone_assign. alone_run. alone_end.
  eexists. split; [reflexivity |]. cbn [fst snd Counter_basket Counter_rung]. split; [reflexivity |].
  read_close. exact (read_put r_Basket _ _ _ _ _ _ _ _ Hr1 Hput eq_refl Hafter).
Qed.

(** ** What each member is *)

Lemma Lemmas_Model_counter_count (count : Counter -> Z) :
  Computes.computed Code_counter_count (fun state arguments => (count state, state)) ->
  forall s, count s = Counter_rung s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_count_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_counter_ring (ring : Counter -> Item -> Z * Counter) :
  Computes.computed Code_counter_ring
    (fun state arguments => ring state (fst arguments)) ->
  forall s i, ring s i =
    (Basket_total (Counter_basket s) + (Item_net i + Pricing_tax (Basket_pricing (Counter_basket s))),
     Counter_mk (Basket_mk (Basket_pricing (Counter_basket s)) (Basket_total (Counter_basket s) +
       (Item_net i + Pricing_tax (Basket_pricing (Counter_basket s))))) (Counter_rung s + 1)).
Proof. intros H s i. exact (computed_model _ _ _ Lemmas_ring_runs H eq_refl s (i, tt)). Qed.
