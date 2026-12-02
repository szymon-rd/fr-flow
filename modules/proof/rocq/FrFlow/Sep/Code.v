(** The logic's rules for code as statements (`FrFlow/Code/Anf.v`).

    A function of the code runs step after step (`Anf.exec`). A step that runs no operation is a step of the machine
    that touches no state; one that runs an operation is that operation's program, by the rule of each of the
    machine's operations (`Rules.v`), and then the steps that follow. A call runs the statement the code has for
    it (`Conforms.run`). *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import ZArith.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export Rules.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms Outside.
From FrFlow.Code Require Anf Prims.
From FrFlow.Rules Require Import Walk.

Section code.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list val → option (Machine.P code obj (Machine.res code obj))).

  Abbreviation prog := (Machine.P code obj).
  Abbreviation wpc := (wpP (Conforms.run known) named).

  (** What a configuration is after one step, with what follows the function. *)
  Definition stepped {A} (c : Anf.config) (k : outcome val → prog A) : prog A :=
    match Anf.step T c with
    | Anf.Tau c' => Iter (Anf.turn T) c' k
    | Anf.Eff p g => pbind p (λ o, Iter (Anf.turn T) (g o) k)
    | Anf.Halt o => k o
    end.

  Lemma unfold_turn {A} (c : Anf.config) (k : outcome val → prog A) :
    unfold_iter (Anf.turn T) c k = stepped c k.
  Proof.
    unfold unfold_iter, Anf.turn, stepped. destruct (Anf.step T c) as [c' | B p g | o]; simpl; [done | | done].
    by rewrite Anf.pbind_pbind.
  Qed.

  (** One step of a function. *)
  Lemma wpc_step {A} t (c : Anf.config) (k : outcome val → prog A) E Φ :
    ▷ wpc t (stepped c k) E Φ ⊢ wpc t (Iter (Anf.turn T) c k) E Φ.
  Proof. iIntros "H". iApply wpP_iter_then. by rewrite unfold_turn. Qed.

  (** The steps that only move data. *)
  Lemma wpc_skip {A} n t (c : Anf.config) (k : outcome val → prog A) E Φ :
    wpc t (Iter (Anf.turn T) (Anf.skip T n c) k) E Φ ⊢ wpc t (Iter (Anf.turn T) c k) E Φ.
  Proof.
    revert c. induction n as [| n IH]; intros c; [done |].
    simpl. destruct (Anf.silent c); [| done].
    destruct (Anf.step T c) as [c' | B p g | o] eqn:Hstep; [| done | done].
    iIntros "H". iApply wpc_step. unfold stepped. rewrite Hstep. iNext. by iApply IH.
  Qed.

  (** The steps that only move data, then one more. *)
  Lemma wpc_stepped {A} n t (c : Anf.config) (k : outcome val → prog A) E Φ :
    ▷ wpc t (stepped (Anf.skip T n c) k) E Φ ⊢ wpc t (Iter (Anf.turn T) c k) E Φ.
  Proof. iIntros "H". iApply (wpc_skip n). by iApply wpc_step. Qed.

  (** A variable of a method read: the read of the object that holds it. *)
  Lemma held_var (c : string) (r : nat) :
    is_var c = true → Meaning.held (VObj (Ref c r)) = oop (ObjGet r var_field).
  Proof. intros Hvar. unfold Meaning.held. by rewrite Hvar. Qed.

  (** A call: the statement the code has for it. *)
  Lemma wpc_call {A} t (c : code) arg (k : Machine.res code obj → prog A) E Φ :
    ▷ wpc t (pbind (Conforms.run known c arg) k) E Φ ⊢ wpc t (Call c arg k) E Φ.
  Proof. apply wpP_call_then. Qed.

End code.

(** ** Going through a statement

    A proof goes through a function as it runs: `wpc_steps` to the operation it runs next, `wpc_op` to what that
    operation is for the machine, `wpc_vis` and the operation's rule (`Rules.v`) for each operation of the
    machine in it, and again. *)

(** The steps that only move data, computed (`Walk.anf_skipped`), then the step after them: the goal is left at
    the operation the statement runs next, at the statement a branch takes, or at the function's result. *)
Ltac wpc_steps T known named :=
  lazymatch goal with
  | |- environments.envs_entails _ (wpP _ _ _ (Iter (Anf.turn T) ?c ?k) _ _) =>
      let skipped := anf_skipped T c in
      lazymatch skipped with
      | (true, ?c') =>
          iApply (wpc_stepped T known named 400);
          lazymatch goal with |- context [Anf.skip T 400 ?c0] => change (Anf.skip T 400 c0) with c' end; iNext;
          lazy beta iota zeta delta [stepped Anf.step Anf.step_eval Anf.step_cont Anf.run Anf.cont
            Anf.abort Anf.eval_atom Anf.eval_atoms Anf.eval_captures Anf.captured_scope Anf.eval_prim
            Anf.with_val Anf.with_vals Anf.with_exn Anf.with_join Anf.joined Anf.bound Anf.prim_atoms
            Anf.unbound forallb Anf.assoc Anf.c_env Anf.c_focus
            Anf.c_kont Anf.e_captured Anf.e_locals Anf.e_exns Anf.e_joins Value.lookup Prims.captured_value
            String.eqb Ascii.eqb Bool.eqb Nat.eqb length map app negb andb orb fst snd Anf.exec_prim]
      end
  end.

(** The steps that only move data, and no step after them: the goal is left at the configuration they reach.
    At a loop that is its head (`Anf.While`), where what holds at each turn is said. *)
Ltac wpc_skips T known named :=
  lazymatch goal with
  | |- environments.envs_entails _ (wpP _ _ _ (Iter (Anf.turn T) ?c ?k) _ _) =>
      let skipped := anf_skipped T c in
      lazymatch skipped with
      | (true, ?c') =>
          iApply (wpc_skip T known named 400);
          lazymatch goal with |- context [Anf.skip T 400 ?c0] => change (Anf.skip T 400 c0) with c' end
      end
  end.

(** The program an operation of a statement is, computed to what it does first. Arithmetic, and what a proof
    is asked of a value, stay as they are. *)
Ltac wpc_op :=
  lazymatch goal with
  | |- environments.envs_entails _ (wpP _ _ _ (pbind ?p ?f) _ _) =>
      let p' := eval lazy beta iota zeta delta -[Z.gtb Z.ltb Z.leb Z.geb Z.eqb Z.add Z.sub Z.mul Z.opp Z.div
        Z.modulo Z.pow wrap Meaning.implemented Meaning.held Meaning.equal val_eqb Meaning.volatile] in p in
      change (pbind p f) with (pbind p' f); cbn [pbind]
  end.

(** A read of a variable of a method (`PGetVar`), as the read of the field of the object that holds it. *)
Ltac wpc_var := rewrite held_var; [| reflexivity]; cbn [oop pbind].

(** An operation of the machine with what follows it: the operation alone, for its rule, then the rest. *)
Ltac wpc_vis :=
  lazymatch goal with
  | |- environments.envs_entails _ (wpP _ _ _ (Vis ?o ?K) _ _) =>
      change (Vis o K) with (pbind (Vis o Ret) K); iApply wpP_bind
  end.
