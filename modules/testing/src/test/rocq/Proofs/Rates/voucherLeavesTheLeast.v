Require Import FrFlowGen.Rates.voucherLeavesTheLeast.Spec.
Require Import Proofs.Rates.Lemmas.

Lemma voucherLeavesTheLeast_Proofs_impl : voucherLeavesTheLeast_Obl_impl.
Proof.
  unfold voucherLeavesTheLeast_Obl_impl, voucherLeavesTheLeast_claim. intros least charge leasts charges s p Hv.
  rewrite (Lemmas_Model_rates_least _ leasts), (Lemmas_Model_rates_charge _ charges).
  destruct p as [d [worth |]]; cbn in *; [| contradiction].
  destruct (Z.ltb_spec (match d with
                        | Delivery_Collected => 0
                        | Delivery_Posted fee => fee
                        | Delivery_Courier fee surcharge => fee + surcharge
                        end - worth) (Rating_least s)); lia.
Qed.
