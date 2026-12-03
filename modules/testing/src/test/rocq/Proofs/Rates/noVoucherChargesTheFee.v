Require Import FrFlowGen.Rates.noVoucherChargesTheFee.Spec.
Require Import Proofs.Rates.Lemmas.

Lemma noVoucherChargesTheFee_Proofs_impl : noVoucherChargesTheFee_Obl_impl.
Proof.
  unfold noVoucherChargesTheFee_Obl_impl, noVoucherChargesTheFee_claim. intros charge fee charges fees s p Hv.
  rewrite (Lemmas_Model_rates_fee _ fees), (Lemmas_Model_rates_charge _ charges).
  destruct p as [d [worth |]]; cbn in *; [| reflexivity]. exfalso. apply Hv. discriminate.
Qed.
