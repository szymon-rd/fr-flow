Require Export FrFlowGen.Ringing.Readings.
Require Export FrFlowGen.Ringing.Code.
Require Import FrFlowGen.Ringing.Code.Functions.
Require Import FrFlow.Rules.Sequential.

(** `price`, called on a flat price list as the list it is or as a price list: the item's net price and the tax. *)
Lemma Lemmas_price t (σ : state) owner on vi st i :
  In owner ["frflow.eval.prices.Prices$.FlatPricing"; "frflow.eval.prices.Prices$.Pricing"] ->
  read r_Pricing (s_obj σ) on = Some st -> read r_Item (s_obj σ) vi = Some i ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member owner "price" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")) (VList [on; vi])) σ
    (fun r σ' => σ' = σ /\ r = inr (vbig (Item_net i + Pricing_tax st))).
Proof.
  intros Ho Hs Hi. read_open Hs. read_open Hi. read_plain.
  destruct Ho as [<- | [<- | []]]; alone_enter Code_table Code_classes t Code_functions; alone_run Code_table;
    alone_end; split; reflexivity.
Qed.

Lemma Lemmas_price_runs :
  Computes.models (Conforms.run Code_classes) r_Pricing (p_cons r_Item p_nil) r_Z
    (Member "frflow.eval.prices.Prices$.FlatPricing" "price" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")
    (fun s a => (Item_net (fst a) + Pricing_tax s, s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_price; [left; reflexivity | exact Hs | exact Hv] |].
  intros r σ' [-> ->]. eexists. split; [reflexivity |]. split; [reflexivity | exact Hs].
Qed.

(** `tax` is what the object holds as it. *)
Lemma Lemmas_tax_runs :
  Computes.models (Conforms.run Code_classes) r_Pricing p_nil r_Z
    (Member "frflow.eval.prices.Prices$.FlatPricing" "tax" "") (fun s a => (Pricing_tax s, s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field Code_table Code_classes t Code_functions.
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hst].
Qed.

(** `due`: the total the basket holds. *)
Lemma Lemmas_due_runs :
  Computes.models (Conforms.run Code_classes) r_Basket p_nil r_Z
    (Member "frflow.eval.prices.Prices$.PricedBasket" "due" ":scala.math.BigInt") (fun s a => (Basket_total s, s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter Code_table Code_classes t Code_functions. alone_run Code_table. alone_end.
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

(** `add`, called on a priced basket as the basket it is or as a basket: the item's price by the price list the
    basket holds is added to its total, which is given. Every object of another class is as it was. *)
Lemma Lemmas_add t (σ : state) owner on vi st i :
  In owner ["frflow.eval.prices.Prices$.PricedBasket"; "frflow.eval.prices.Prices$.Basket"] ->
  read r_Basket (s_obj σ) on = Some st -> read r_Item (s_obj σ) vi = Some i ->
  total (Conforms.run Code_classes) t
    (Conforms.run Code_classes
       (Method (Member owner "add" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")) (VList [on; vi])) σ
    (fun r σ' => r = inr (vbig (Basket_total st + (Item_net i + Pricing_tax (Basket_pricing st)))) /\
       read r_Basket (s_obj σ') on =
         Some (Basket_mk (Basket_pricing st) (Basket_total st + (Item_net i + Pricing_tax (Basket_pricing st)))) /\
       agree ["frflow.eval.prices.Prices$.BasketCounter"; "frflow.eval.prices.Prices$.Item"] (s_obj σ) (s_obj σ')).
Proof.
  intros Ho Hs Hi. pose proof Hs as Hst. read_open Hs. read_plain.
  destruct Ho as [<- | [<- | []]]; alone_enter Code_table Code_classes t Code_functions; alone_run Code_table;
    (alone_called Lemmas_price; [right; left; reflexivity | exact Hv | exact Hi |]); intros res σ1 [-> ->];
    alone_run Code_table; alone_assign Code_table Code_classes t; alone_run Code_table; alone_end;
    (split; [reflexivity |]); cbn [Basket_total Basket_pricing];
    (split; [read_close | eapply put_agree; [exact Hr | reflexivity | exact Hput]]);
    exact (read_put r_Pricing _ _ _ _ _ _ _ _ Hr Hput eq_refl Hv).
Qed.

Lemma Lemmas_add_runs :
  Computes.models (Conforms.run Code_classes) r_Basket (p_cons r_Item p_nil) r_Z
    (Member "frflow.eval.prices.Prices$.PricedBasket" "add" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")
    (fun s a => (Basket_total s + (Item_net (fst a) + Pricing_tax (Basket_pricing s)),
       Basket_mk (Basket_pricing s) (Basket_total s + (Item_net (fst a) + Pricing_tax (Basket_pricing s))))).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_add; [left; reflexivity | exact Hs | exact Hv] |].
  intros r σ' (-> & Hafter & _). eexists. split; [reflexivity |]. split; [reflexivity | exact Hafter].
Qed.

(** ** What each member is *)

Lemma Lemmas_Model_pricing_price (price : Pricing -> Item -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Pricing (p_cons r_Item p_nil) r_Z
    (Member "frflow.eval.prices.Prices$.FlatPricing" "price" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")
    (fun st a => (price st (fst a), st)) ->
  forall s i, price s i = Item_net i + Pricing_tax s.
Proof. intros H s i. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_price_runs H eq_refl s (i, tt))). Qed.

Lemma Lemmas_Model_pricing_tax (tax : Pricing -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Pricing p_nil r_Z
    (Member "frflow.eval.prices.Prices$.FlatPricing" "tax" "") (fun st a => (tax st, st)) ->
  forall s, tax s = Pricing_tax s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_tax_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_basket_due (due : Basket -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Basket p_nil r_Z
    (Member "frflow.eval.prices.Prices$.PricedBasket" "due" ":scala.math.BigInt") (fun st a => (due st, st)) ->
  forall s, due s = Basket_total s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_due_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_basket_add (add : Basket -> Item -> Z * Basket) :
  Computes.computed (Conforms.run Code_classes) r_Basket (p_cons r_Item p_nil) r_Z
    (Member "frflow.eval.prices.Prices$.PricedBasket" "add" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")
    (fun st a => add st (fst a)) ->
  forall s i, add s i = (Basket_total s + (Item_net i + Pricing_tax (Basket_pricing s)),
    Basket_mk (Basket_pricing s) (Basket_total s + (Item_net i + Pricing_tax (Basket_pricing s)))).
Proof. intros H s i. exact (computed_model _ _ _ _ _ _ _ Lemmas_add_runs H eq_refl s (i, tt)). Qed.

(** ** The counter *)

(** `count`: what the counter has rung. *)
Lemma Lemmas_count_runs :
  Computes.models (Conforms.run Code_classes) r_Counter p_nil r_Z
    (Member "frflow.eval.prices.Prices$.BasketCounter" "count" ":scala.math.BigInt") (fun s a => (Counter_rung s, s)).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter Code_table Code_classes t Code_functions. alone_run Code_table. alone_end.
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

(** `ring`: the item is added to the basket the counter holds, one more is rung, and what the basket then has due
    is given. *)
Lemma Lemmas_ring_runs :
  Computes.models (Conforms.run Code_classes) r_Counter (p_cons r_Item p_nil) r_Z
    (Member "frflow.eval.prices.Prices$.BasketCounter" "ring" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")
    (fun s a =>
       (Basket_total (Counter_basket s) + (Item_net (fst a) + Pricing_tax (Basket_pricing (Counter_basket s))),
        Counter_mk (Basket_mk (Basket_pricing (Counter_basket s)) (Basket_total (Counter_basket s) +
          (Item_net (fst a) + Pricing_tax (Basket_pricing (Counter_basket s))))) (Counter_rung s + 1))).
Proof.
  intros t σ on args st a (_ & Hs & Hargs). read_args Hargs. rename v into vi. rename Hv into Hi.
  pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter Code_table Code_classes t Code_functions. alone_run Code_table.
  alone_called Lemmas_add; [right; left; reflexivity | exact Hv | exact Hi |]. intros res σ1 (-> & Hafter & Hkept).
  pose proof (Hkept _ _ _ Hr (or_introl eq_refl)) as Hr1.
  alone_run Code_table. alone_assign Code_table Code_classes t. alone_run Code_table. alone_end.
  eexists. split; [reflexivity |]. cbn [fst snd Counter_basket Counter_rung]. split; [reflexivity |].
  read_close. exact (read_put r_Basket _ _ _ _ _ _ _ _ Hr1 Hput eq_refl Hafter).
Qed.

(** ** What each member is *)

Lemma Lemmas_Model_counter_count (count : Counter -> Z) :
  Computes.computed (Conforms.run Code_classes) r_Counter p_nil r_Z
    (Member "frflow.eval.prices.Prices$.BasketCounter" "count" ":scala.math.BigInt") (fun st a => (count st, st)) ->
  forall s, count s = Counter_rung s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ _ _ _ _ Lemmas_count_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_counter_ring (ring : Counter -> Item -> Z * Counter) :
  Computes.computed (Conforms.run Code_classes) r_Counter (p_cons r_Item p_nil) r_Z
    (Member "frflow.eval.prices.Prices$.BasketCounter" "ring" "frflow.eval.prices.Prices$.Item:scala.math.BigInt")
    (fun st a => ring st (fst a)) ->
  forall s i, ring s i =
    (Basket_total (Counter_basket s) + (Item_net i + Pricing_tax (Basket_pricing (Counter_basket s))),
     Counter_mk (Basket_mk (Basket_pricing (Counter_basket s)) (Basket_total (Counter_basket s) +
       (Item_net i + Pricing_tax (Basket_pricing (Counter_basket s))))) (Counter_rung s + 1)).
Proof. intros H s i. exact (computed_model _ _ _ _ _ _ _ Lemmas_ring_runs H eq_refl s (i, tt)). Qed.
