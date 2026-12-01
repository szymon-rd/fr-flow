(** The logic's rules for code as statements (`FrFlow/Code/Ir.v`).

    A unit of code runs step after step (`Ir.exec`). A step that runs no operation is a step of the machine
    that touches no state; one that runs an operation is that operation's program, by the rule of each of the
    machine's operations (`Rules.v`), and then the steps that follow. A call runs the statement the code has for
    it (`Conforms.run`). *)

From iris.proofmode Require Import proofmode.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export Rules.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Ir.

Section code.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list val → option (Machine.P code obj (Machine.res code obj))).

  Abbreviation prog := (Machine.P code obj).
  Abbreviation wpc := (wpP (Conforms.run known) named).

  (** What a configuration is after one step, with what follows the unit. *)
  Definition stepped {A} (c : Ir.config) (k : outcome val → prog A) : prog A :=
    match Ir.step T c with
    | Ir.Tau c' => Iter (Ir.turn T) c' k
    | Ir.Runs p g => pbind p (λ o, Iter (Ir.turn T) (g o) k)
    | Ir.Ends o => k o
    end.

  Lemma unfold_turn {A} (c : Ir.config) (k : outcome val → prog A) :
    unfold_iter (Ir.turn T) c k = stepped c k.
  Proof.
    unfold unfold_iter, Ir.turn, stepped. destruct (Ir.step T c) as [c' | B p g | o]; simpl; [done | | done].
    by rewrite Ir.pbind_pbind.
  Qed.

  (** One step of a unit. *)
  Lemma wpc_step {A} t (c : Ir.config) (k : outcome val → prog A) E Φ :
    ▷ wpc t (stepped c k) E Φ ⊢ wpc t (Iter (Ir.turn T) c k) E Φ.
  Proof. iIntros "H". iApply wpP_iter_then. by rewrite unfold_turn. Qed.

  (** The steps that only move data. *)
  Lemma wpc_skip {A} n t (c : Ir.config) (k : outcome val → prog A) E Φ :
    wpc t (Iter (Ir.turn T) (Ir.skip T n c) k) E Φ ⊢ wpc t (Iter (Ir.turn T) c k) E Φ.
  Proof.
    revert c. induction n as [| n IH]; intros c; [done |].
    simpl. destruct (Ir.silent c); [| done].
    destruct (Ir.step T c) as [c' | B p g | o] eqn:Hstep; [| done | done].
    iIntros "H". iApply wpc_step. unfold stepped. rewrite Hstep. iNext. by iApply IH.
  Qed.

  (** The steps that only move data, then one more. *)
  Lemma wpc_stepped {A} n t (c : Ir.config) (k : outcome val → prog A) E Φ :
    ▷ wpc t (stepped (Ir.skip T n c) k) E Φ ⊢ wpc t (Iter (Ir.turn T) c k) E Φ.
  Proof. iIntros "H". iApply (wpc_skip n). by iApply wpc_step. Qed.

  (** A call: the statement the code has for it. *)
  Lemma wpc_call {A} t (c : code) arg (k : Machine.res code obj → prog A) E Φ :
    ▷ wpc t (pbind (Conforms.run known c arg) k) E Φ ⊢ wpc t (Call c arg k) E Φ.
  Proof. apply wpP_call_then. Qed.

End code.
