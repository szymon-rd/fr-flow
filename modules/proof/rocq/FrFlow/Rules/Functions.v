(** The rules of the library's functions that are given functions (`Total.total`).

    A program that gives a value or throws (`Value.X`) yields a value when it ends giving one (`yields`).
    A function of the library that goes through a list (`Library.first`, `any`, `keep`, `each`, `fold`) yields
    what the list's own function gives of it, where the function it is given yields, of each element, what a
    function on values gives; what holds of the state before (`I`) holds after, where each call keeps it. *)

From Stdlib Require Import String List.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Value FrFlow.Scala.Library.
Require Import FrFlow.Rules.Total.
Import ListNotations.

Section Yields.

  Variable interp : code -> val -> Machine.P code obj (Machine.res code obj).
  Variable t : tid.

  Abbreviation state := (Machine.state code obj).
  Abbreviation total := (Total.total interp t).

  Definition yields {A : Type} (m : X A) (σ : state) (R : A -> state -> Prop) : Prop :=
    total m σ (fun o σ' => match o with Ok a => R a σ' | _ => False end).

  Lemma yields_ret {A} (a : A) σ (R : A -> state -> Prop) : R a σ -> yields (oret a) σ R.
  Proof. intros H. apply total_ret. exact H. Qed.

  Lemma yields_wand {A} (m : X A) σ (R R' : A -> state -> Prop) :
    yields m σ R -> (forall a σ', R a σ' -> R' a σ') -> yields m σ R'.
  Proof. intros H HR. eapply total_wand; [exact H |]. intros [a | e | v from] σ'; cbn; auto. Qed.

  (** What follows a program that yields. *)
  Lemma total_after {A B} (m : X A) (k : outcome A -> Machine.P code obj B) σ (Q : B -> state -> Prop) :
    yields m σ (fun a σ' => total (k (Ok a)) σ' Q) -> total (pbind m k) σ Q.
  Proof.
    intros H. apply total_bind. eapply total_wand; [exact H |]. intros [a | e | v from] σ'; cbn; tauto.
  Qed.

  Lemma yields_bind {A B} (m : X A) (f : A -> X B) σ (R : B -> state -> Prop) :
    yields m σ (fun a σ' => yields (f a) σ' R) -> yields (obind m f) σ R.
  Proof. intros H. apply total_after. exact H. Qed.

  (** A function value called: what its call gives. *)
  Lemma yields_call (c : code) (args : list val) σ (R : val -> state -> Prop) :
    total (interp c (VList args)) σ (fun r σ' => exists v, r = inr v /\ R v σ') ->
    yields (apply_fn (VCode c) args) σ R.
  Proof.
    intros H. apply total_call, total_bind. eapply total_wand; [exact H |].
    intros r σ' (v & -> & Hv). apply total_ret. exact Hv.
  Qed.

  (** A function value called for a truth value. *)
  Lemma yields_test (c : code) (args : list val) σ (R : bool -> state -> Prop) :
    total (interp c (VList args)) σ (fun r σ' => exists b, r = inr (VBool b) /\ R b σ') ->
    yields (r <~ apply_fn (VCode c) args ;; truth r) σ R.
  Proof.
    intros H. apply yields_bind, yields_call. eapply total_wand; [exact H |].
    intros r σ' (b & -> & Hb). exists (VBool b). split; [reflexivity |]. apply yields_ret. exact Hb.
  Qed.

  (** ** Through a list *)

  Variable I : state -> Prop.

  Lemma yields_first (p : val -> X bool) (f : val -> bool) xs σ :
    I σ -> (forall x σ1, In x xs -> I σ1 -> yields (p x) σ1 (fun b σ2 => b = f x /\ I σ2)) ->
    yields (first p xs) σ (fun y σ' => y = find f xs /\ I σ').
  Proof.
    revert σ. induction xs as [| x xs IH]; intros σ HI Hp; cbn.
    - apply yields_ret. auto.
    - apply yields_bind. eapply yields_wand; [apply Hp; cbn; auto |]. intros b σ' [-> HI'].
      destruct (f x); [apply yields_ret; auto |]. apply IH; [exact HI' |]. intros y σ1 Hin. apply Hp. cbn. auto.
  Qed.

  Lemma yields_any (p : val -> X bool) (f : val -> bool) xs σ :
    I σ -> (forall x σ1, In x xs -> I σ1 -> yields (p x) σ1 (fun b σ2 => b = f x /\ I σ2)) ->
    yields (any p xs) σ (fun y σ' => y = existsb f xs /\ I σ').
  Proof.
    revert σ. induction xs as [| x xs IH]; intros σ HI Hp; cbn.
    - apply yields_ret. auto.
    - apply yields_bind. eapply yields_wand; [apply Hp; cbn; auto |]. intros b σ' [-> HI'].
      destruct (f x); [apply yields_ret; auto |]. apply IH; [exact HI' |]. intros y σ1 Hin. apply Hp. cbn. auto.
  Qed.

  Lemma yields_keep (p : val -> X bool) (f : val -> bool) xs σ :
    I σ -> (forall x σ1, In x xs -> I σ1 -> yields (p x) σ1 (fun b σ2 => b = f x /\ I σ2)) ->
    yields (keep p xs) σ (fun ys σ' => ys = filter f xs /\ I σ').
  Proof.
    revert σ. induction xs as [| x xs IH]; intros σ HI Hp; cbn.
    - apply yields_ret. auto.
    - apply yields_bind. eapply yields_wand; [apply Hp; cbn; auto |]. intros b σ' [-> HI'].
      apply yields_bind. eapply yields_wand; [apply IH; [exact HI' |]; intros y σ1 Hin; apply Hp; cbn; auto |].
      intros ys σ2 [-> HI2]. apply yields_ret. destruct (f x); auto.
  Qed.

  Lemma yields_each (g : val -> X val) (f : val -> val) xs σ :
    I σ -> (forall x σ1, In x xs -> I σ1 -> yields (g x) σ1 (fun y σ2 => y = f x /\ I σ2)) ->
    yields (each g xs) σ (fun ys σ' => ys = map f xs /\ I σ').
  Proof.
    revert σ. induction xs as [| x xs IH]; intros σ HI Hg; cbn.
    - apply yields_ret. auto.
    - apply yields_bind. eapply yields_wand; [apply Hg; cbn; auto |]. intros y σ' [-> HI'].
      apply yields_bind. eapply yields_wand; [apply IH; [exact HI' |]; intros z σ1 Hin; apply Hg; cbn; auto |].
      intros ys σ2 [-> HI2]. apply yields_ret. auto.
  Qed.

  (** A fold: what is carried through the list meets `J` at each element. *)
  Lemma yields_fold (g : val -> val -> X val) (f : val -> val -> val) (J : val -> Prop) xs z σ :
    I σ -> J z ->
    (forall acc x σ1, In x xs -> J acc -> I σ1 -> yields (g acc x) σ1 (fun y σ2 => y = f acc x /\ J y /\ I σ2)) ->
    yields (fold g z xs) σ (fun y σ' => y = fold_left f xs z /\ J y /\ I σ').
  Proof.
    revert z σ. induction xs as [| x xs IH]; intros z σ HI HJ Hg; cbn.
    - apply yields_ret. auto.
    - apply yields_bind. eapply yields_wand; [apply Hg; cbn; auto |]. intros y σ' (-> & HJ' & HI').
      apply IH; auto. intros acc w σ1 Hin. apply Hg. cbn. auto.
  Qed.

End Yields.
