Require Export FrFlowGen.Payments.Whole.Spec.
Require Import Proofs.Payments.Lemmas.

(** The conditions of the payment stream's claims FrFlow's search found no values for, each shown to hold of values
    given here. Of the ledger: one in which the payment `p1` is marked has it posted. Of the handler: one in which
    `p1`, of 30 on a card with a limit of 100, is decided, approved and marked as posted. Each member is first
    replaced by the function its model lemma says the code computes; `frflow_evaluate` then runs those. *)

Lemma Whole_Proofs_satisfiable_1_postKeepsPosted : Whole_Obl_satisfiable_1_postKeepsPosted.
Proof.
  Computes.frflow_modelled ltac:(Computes.modelled_by Lemmas_Model_ledger_post;
    Computes.modelled_by Lemmas_Model_ledger_posted).
  exists (Ledger_mk [] ["p1"%string]). exists "p1"%string. exists (Payment_mk 0 "p1" "card" "shop" 30 1).
  frflow_evaluate.
Qed.

Lemma Whole_Proofs_satisfiable_1_appliedStaysApplied : Whole_Obl_satisfiable_1_appliedStaysApplied.
Proof.
  Computes.frflow_modelled ltac:(Computes.modelled_by Lemmas_Model_handler_handle;
    Computes.modelled_by Lemmas_Model_ledger_post; Computes.modelled_by Lemmas_Model_ledger_posted;
    Computes.modelled_by Lemmas_Model_limits_approved; Computes.modelled_by Lemmas_Model_limits_authorise;
    Computes.modelled_by Lemmas_Model_limits_decided; Computes.modelled_by Lemmas_Model_offsets_commit).
  exists (PaymentHandler_mk (CardLimits_mk 100 [Decision_mk "p1" "card" 1 30 True]) (Ledger_mk [] ["p1"%string])
    (ConsumerOffsets_mk 0)).
  exists "p1"%string. exists (Payment_mk 0 "p1" "card" "shop" 30 1).
  frflow_evaluate.
Qed.
