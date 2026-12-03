(** The rules of code run by one thread, alone (`Total.total`).

    A function of the code runs step after step (`Anf.exec`). A step that runs no operation changes nothing;
    one that runs an operation is that operation's program, by the rule here of each operation of the machine
    it is made of; a call runs the function the code has for it (`Conforms.run`). The state is the machine's:
    a rule says what an operation needs of it and what it leaves. *)

From Stdlib Require Import String List ZArith Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Code.Conforms FrFlow.Code.Outside.
Require FrFlow.Code.Anf FrFlow.Code.Prims.
Require Import FrFlow.Rules.Walk FrFlow.Rules.Total.
Import ListNotations.

Definition state : Type := Machine.state code obj.

(** The heap with one more object, or one object changed. *)
Lemma finite_set_obj (σ : state) r o : finite σ -> finite (set_obj σ r o).
Proof.
  intros [n H]. exists (S (Nat.max n r)). intros r' Hr'. destruct (H r' ltac:(lia)) as (Ht & Ho & He).
  cbn. unfold upd. destruct (Nat.eq_dec r' r); [lia | auto].
Qed.

Lemma finite_room (σ : state) : finite σ -> exists r, s_obj σ r = None.
Proof. intros [n H]. exists n. apply (H n). lia. Qed.

Section Alone.

  Variable T : table.
  Variable known : classes.
  Variable t : tid.

  Abbreviation P := (Machine.P code obj).
  Abbreviation alone := (total (Conforms.run known) t).

  (** ** The steps of a function *)

  Lemma alone_step {A} (c : Anf.config) (k : outcome val -> P A) σ (Q : A -> state -> Prop) :
    alone (Anf.stepped T c k) σ Q -> alone (Iter (Anf.turn T) c k) σ Q.
  Proof. intros H. apply total_iter. rewrite Anf.unfold_turn. exact H. Qed.

  (** The steps that only move data. *)
  Lemma alone_skip {A} n (c : Anf.config) (k : outcome val -> P A) σ (Q : A -> state -> Prop) :
    alone (Iter (Anf.turn T) (Anf.skip T n c) k) σ Q -> alone (Iter (Anf.turn T) c k) σ Q.
  Proof.
    revert c. induction n as [| n IH]; intros c; [auto |].
    cbn. destruct (Anf.silent c); [| auto].
    destruct (Anf.step T c) as [c' | B p g | o] eqn:Hstep; [| auto | auto].
    intros H. apply alone_step. unfold Anf.stepped. rewrite Hstep. apply IH. exact H.
  Qed.

  Lemma alone_stepped {A} n (c : Anf.config) (k : outcome val -> P A) σ (Q : A -> state -> Prop) :
    alone (Anf.stepped T (Anf.skip T n c) k) σ Q -> alone (Iter (Anf.turn T) c k) σ Q.
  Proof. intros H. apply (alone_skip n). apply alone_step. exact H. Qed.

  (** ** The machine's operations on objects *)

  (** A field read. *)
  Lemma alone_get {A} r name cls fields v (k : exn + val -> P A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> writer fields name = None -> field fields name = Some v ->
    alone (k (inr v)) σ Q -> alone (Vis (ObjGet r name) k) σ Q.
  Proof.
    intros Ho Hw Hf H. apply total_vis; [reflexivity | |]; cbn; rewrite Ho, Hw, Hf.
    - eauto.
    - intros x σ' F [-> ->]. auto.
  Qed.

  (** A field marked as being written. *)
  Lemma alone_mark {A} r name cls fields (k : exn + unit -> P A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> writer fields name = None ->
    alone (k (inr tt)) (set_obj σ r (cls, with_field fields (writing name) (VTid t))) Q ->
    alone (Vis (ObjMark r name) k) σ Q.
  Proof.
    intros Ho Hw H. apply total_vis; [reflexivity | |]; cbn; rewrite Ho, Hw.
    - eauto.
    - intros x σ' F [-> ->]. split; [apply finite_set_obj; exact F | exact H].
  Qed.

  (** A field written, by the thread that marked it or with no mark. *)
  Lemma alone_set {A} r name (v : val) cls fields (k : exn + unit -> P A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> (writer fields name = Some t \/ writer fields name = None) ->
    alone (k (inr tt)) (set_obj σ r (cls, Machine.written fields name v)) Q ->
    alone (Vis (ObjSet r name v) k) σ Q.
  Proof.
    intros Ho Hw H. apply total_vis; [reflexivity | |]; cbn; rewrite Ho.
    - intros _. destruct Hw as [-> | ->]; [rewrite Nat.eqb_refl |]; eauto.
    - intros x σ' F. destruct Hw as [-> | ->]; [rewrite Nat.eqb_refl |]; intros [-> ->];
        (split; [apply finite_set_obj; exact F | exact H]).
  Qed.

  (** An object made: at any place that held none. *)
  Lemma alone_new {A} cls fields (k : exn + nat -> P A) (σ : state) (Q : A -> state -> Prop) :
    (forall r, s_obj σ r = None -> alone (k (inr r)) (set_obj σ r (cls, fields)) Q) ->
    alone (Vis (ObjNew cls fields) k) σ Q.
  Proof.
    intros H. apply total_vis; [reflexivity | |]; cbn.
    - intros F. destruct (finite_room σ F) as [r Hr]. exists (inr r), (set_obj σ r (cls, fields)), r. auto.
    - intros x σ' F (r & Hr & -> & ->). split; [apply finite_set_obj; exact F | exact (H r Hr)].
  Qed.

  (** An object's class. *)
  Lemma alone_class {A} r cls fields (k : exn + string -> P A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> alone (k (inr cls)) σ Q -> alone (Vis (ObjClass r) k) σ Q.
  Proof.
    intros Ho H. apply total_vis; [reflexivity | |]; cbn; rewrite Ho.
    - eauto.
    - intros x σ' F [-> ->]. auto.
  Qed.

  (** A call: the function the code has for it. *)
  Lemma alone_call {A} (c : code) arg (k : Machine.res code obj -> P A) σ (Q : A -> state -> Prop) :
    alone (pbind (Conforms.run known c arg) k) σ Q -> alone (Call c arg k) σ Q.
  Proof. apply total_call. Qed.

  (** ** A function of the code, begun *)

  Variable u : Anf.functions.
  Hypothesis coded : bodies known = Anf.bodies T u.

  (** How a function's steps end: with what the call gives (`Meaning.leave`). *)
  Definition left (k : string) (o : outcome val) : Conforms.program := leave k (Ret o).

  (** A method called on an object or on a module: its function, from its first step. *)
  Lemma alone_method (s : sym) (on : val) (args : list val) cls d b (σ : state) Q :
    class_of_object on = Some cls -> Meaning.captured on = oret [] ->
    match on with VCode _ => False | _ => True end ->
    impl T cls s = Some d -> Anf.fn_method u (def_sym d) = Some b ->
    alone (Iter (Anf.turn T) (Anf.initial (Some on) [] args b) (left (key (def_sym d)))) σ Q ->
    alone (Conforms.run known (Method s) (VList (on :: args))) σ Q.
  Proof.
    intros Hcls Hcap Hon Himpl Hfn H.
    replace (Conforms.run known (Method s) (VList (on :: args))) with (Anf.member T u s on args)
      by (unfold Conforms.run; rewrite coded; reflexivity).
    unfold Anf.member. destruct on; try contradiction; rewrite Hcls, Himpl, Hfn; unfold Anf.on_object, Prims.captured;
      rewrite Hcap; unfold left, leave, Anf.exec, obind, oret in *; cbn [pbind] in *; exact H.
  Qed.

  (** A function value called. *)
  Lemma alone_function (d : tree) (sc : scope) g (args : list val) s b (σ : state) Q :
    body_of d = Some (Ident s) -> Anf.fn_lambda u s = Some b ->
    alone (Iter (Anf.turn T) (Anf.initial None sc args b) (left (key (def_sym d)))) σ Q ->
    alone (Conforms.run known (Fn d sc g) (VList args)) σ Q.
  Proof.
    intros Hbody Hfn H.
    replace (Conforms.run known (Fn d sc g) (VList args))
      with (leave (key (def_sym d)) (Anf.exec T (Anf.initial None sc args b)))
      by (unfold Conforms.run; rewrite coded; cbn [Anf.bodies]; rewrite Hbody, Hfn; reflexivity).
    exact H.
  Qed.

End Alone.

(** ** Going through a function

    A proof goes through a function as it runs: `alone_steps` to the operation it runs next, `alone_op` to what
    that operation is for the machine, the rule of each operation of the machine in it, and again. *)

(** The steps that only move data, computed (`Walk.anf_skipped`), then the step after them: the goal is left at
    the operation the function runs next, or at what it gives. *)
Ltac alone_steps T :=
  lazymatch goal with
  | |- total _ _ (Iter (Anf.turn T) ?c ?k) _ _ =>
      let skipped := anf_skipped T c in
      lazymatch skipped with
      | (true, ?c') =>
          apply (alone_stepped T _ _ 400);
          lazymatch goal with |- context [Anf.skip T 400 ?c0] => change (Anf.skip T 400 c0) with c' end;
          lazy beta iota zeta delta [Anf.stepped Anf.step Anf.step_eval Anf.step_cont Anf.run Anf.cont
            Anf.abort Anf.eval_atom Anf.eval_atoms Anf.eval_captures Anf.captured_scope Anf.eval_prim
            Anf.with_val Anf.with_vals Anf.with_exn Anf.with_join Anf.joined Anf.bound Anf.prim_atoms
            Anf.unbound forallb Anf.assoc Anf.c_env Anf.c_focus
            Anf.c_kont Anf.e_captured Anf.e_locals Anf.e_exns Anf.e_joins Value.lookup Prims.captured_value
            String.eqb Ascii.eqb Bool.eqb Nat.eqb length map app negb andb orb fst snd Anf.exec_prim]
      end
  end.

(** The program an operation of a function is, computed to what it does first. Arithmetic, and what a proof
    is asked of a value, stay as they are. *)
Ltac alone_op :=
  lazymatch goal with
  | |- total ?i ?t (pbind ?p ?f) ?σ ?Q =>
      let p' := eval lazy beta iota zeta delta -[Z.gtb Z.ltb Z.leb Z.geb Z.eqb Z.add Z.sub Z.mul Z.opp Z.div
        Z.modulo Z.pow wrap Meaning.implemented Meaning.held Meaning.equal val_eqb Meaning.volatile] in p in
      change (total i t (pbind p' f) σ Q); cbn [pbind]
  end.

(** A function's end: what its last step gives is what the call gives. *)
Ltac alone_end := lazy beta iota zeta delta [left leave pbind String.eqb Ascii.eqb Bool.eqb]; apply total_ret.
