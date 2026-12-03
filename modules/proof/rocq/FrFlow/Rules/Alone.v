(** The rules of code run by one thread, alone (`Total.total`).

    A function of the code runs step after step (`Anf.exec`). A step that runs no operation changes nothing;
    one that runs an operation is that operation's program, by the rule here of each operation of the machine
    it is made of; a call runs the function the code has for it (`Conforms.run`). The state is the machine's:
    a rule says what an operation needs of it and what it leaves. *)

From Stdlib Require Import String List ZArith Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Code.Conforms FrFlow.Code.Outside FrFlow.Code.Reading.
Require FrFlow.Code.Anf FrFlow.Code.Prims.
Require Import FrFlow.Code.Computes.
Require Import FrFlow.Rules.Walk FrFlow.Rules.Total FrFlow.Rules.Among FrFlow.Rules.Functions.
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

Lemma set_obj_same (σ : state) r o : s_obj (set_obj σ r o) r = Some o.
Proof. cbn. unfold upd. destruct (Nat.eq_dec r r); [reflexivity | contradiction]. Qed.

Lemma set_obj_other (σ : state) r r' o : r' <> r -> s_obj (set_obj σ r o) r' = s_obj σ r'.
Proof. intros Hne. cbn. unfold upd. destruct (Nat.eq_dec r' r); [contradiction | reflexivity]. Qed.

Section Alone.

  Variable T : table.
  Variable known : classes.
  Variable t : tid.

  (** The rules of a function's steps and of the machine's operations hold whatever the others do
      (`Total.interference`); `alone` is the thread with the others of the statement, `quiet` the thread with
      none. A call is run in place where there are none (`alone_call`), and apart among others
      (`alone_apart`). *)
  Context {others : interference}.

  Abbreviation P := (Machine.P code obj).
  Abbreviation alone := (total (Conforms.run known) t).
  Abbreviation quiet := (total (Conforms.run known) t (others := no_others)).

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

  (** A field read, of an object read while no thread writes it. *)
  Lemma alone_read {A} r name cls fields v (k : exn + val -> P A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> plain fields name = Some v ->
    alone (k (inr v)) σ Q -> alone (Vis (ObjGet r name) k) σ Q.
  Proof. intros Ho Hp. destruct (plain_field _ _ _ Hp). eapply alone_get; eassumption. Qed.

  (** A class's initialisation or a lazy value entered, where it has its value: the value. *)
  Lemma alone_entered {A} r name what cls fields v (k : exn + option val -> P A) (σ : state)
      (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> field fields name = Some v ->
    alone (k (inr (Some v))) σ Q -> alone (Vis (Enter r name what) k) σ Q.
  Proof.
    intros Ho Hf H. apply total_vis; [reflexivity | |]; cbn; rewrite Ho, Hf.
    - eauto.
    - intros x σ' F [-> ->]. auto.
  Qed.

  (** A class's initialisation or a lazy value entered, where it has no value and no thread evaluates it: the
      thread is the one that evaluates it. *)
  Lemma alone_entering {A} r name what cls fields (k : exn + option val -> P A) (σ : state)
      (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> field fields name = None -> holder fields name = None ->
    alone (k (inr None)) (set_obj σ r (cls, with_field fields (entered name) (VTid t))) Q ->
    alone (Vis (Enter r name what) k) σ Q.
  Proof.
    intros Ho Hf Hh H. apply total_vis; [reflexivity | |]; cbn; rewrite Ho, Hf, Hh.
    - eauto.
    - intros x σ' F [-> ->]. split; [apply finite_set_obj; exact F | exact H].
  Qed.

  (** A class's initialisation entered by the thread that runs it: the class is to it as good as initialised
      (JLS 12.4.2). *)
  Lemma alone_reentered {A} r name cls fields (k : exn + option val -> P A) (σ : state)
      (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> field fields name = None -> holder fields name = Some t ->
    alone (k (inr (Some VUnit))) σ Q -> alone (Vis (Enter r name OfClass) k) σ Q.
  Proof.
    intros Ho Hf Hh H. apply total_vis; [reflexivity | |]; cbn; rewrite Ho, Hf, Hh.
    - eauto.
    - intros x σ' F (_ & -> & ->). auto.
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

  (** A field assigned (`Meaning.set_field`), of an object no thread writes: the heap is as it was but at the
      object, which holds the value in the field and is as it was in the fields apart from it. *)
  Lemma alone_write {A} cls r name (x old : val) fields (k : outcome val -> P A) (σ : state) Q :
    Meaning.volatile T cls name = false -> s_obj σ r = Some (cls, fields) -> plain fields name = Some old ->
    (forall σ' fields', put (s_obj σ) r (cls, fields') (s_obj σ') -> plain fields' name = Some x ->
       (forall m, apart m name = true -> plain fields' m = plain fields m) -> alone (k (Ok VUnit)) σ' Q) ->
    alone (pbind (Prims.set_field T (VObj (Ref cls r)) name x) k) σ Q.
  Proof.
    intros Hv Ho Hp H. destruct (plain_field _ _ _ Hp) as [Hw _].
    unfold Prims.set_field, Meaning.set_field. rewrite Hv. cbn.
    eapply alone_mark; [exact Ho | exact Hw |]. cbn.
    eapply alone_set.
    - cbn. unfold upd. destruct (Nat.eq_dec r r); [reflexivity | contradiction].
    - left. unfold writer. rewrite field_with_same. reflexivity.
    - cbn. apply (H _ (Machine.written (with_field fields (writing name) (VTid t)) name x)).
      + split; cbn; unfold upd.
        * destruct (Nat.eq_dec r r); [reflexivity | contradiction].
        * intros r' Hne. destruct (Nat.eq_dec r' r); [contradiction | reflexivity].
      + apply plain_written_same.
      + intros m Hm. apply plain_written_other. exact Hm.
  Qed.

  (** An object made: at a place that held none, and the heap is otherwise as it was. *)
  Lemma alone_fresh {A} cls fields (k : exn + nat -> P A) (σ : state) (Q : A -> state -> Prop) :
    (forall r σ', s_obj σ r = None -> put (s_obj σ) r (cls, fields) (s_obj σ') -> alone (k (inr r)) σ' Q) ->
    alone (Vis (ObjNew cls fields) k) σ Q.
  Proof.
    intros H. apply alone_new. intros r Hr. apply H; [exact Hr |]. split; cbn; unfold upd.
    - destruct (Nat.eq_dec r r); [reflexivity | contradiction].
    - intros r' Hne. destruct (Nat.eq_dec r' r); [contradiction | reflexivity].
  Qed.

  (** An object's class. *)
  Lemma alone_class {A} r cls fields (k : exn + string -> P A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> alone (k (inr cls)) σ Q -> alone (Vis (ObjClass r) k) σ Q.
  Proof.
    intros Ho H. apply total_vis; [reflexivity | |]; cbn; rewrite Ho.
    - eauto.
    - intros x σ' F [-> ->]. auto.
  Qed.

  (** A call of the library that only computes, with what it gives: the code goes on with that value. *)
  Lemma alone_computes {A} (call : P (outcome val)) (value : val) (rest : outcome val -> P A) σ
      (Q : A -> state -> Prop) :
    call = oret value -> alone (rest (Ok value)) σ Q -> alone (pbind call rest) σ Q.
  Proof. intros -> H. exact H. Qed.

  (** A call among others that is no step: run in place. *)
  Lemma alone_inplace {A} (c : code) arg (k : Machine.res code obj -> P A) σ (Q : A -> state -> Prop) :
    steps c = false -> alone (pbind (Conforms.run known c arg) k) σ Q -> alone (Call c arg k) σ Q.
  Proof. apply total_inplace. Qed.

  (** A step among others: the others move first, as relied on; the call is run apart, with none, from the
      state they leave, which has room; what it leaves is as guaranteed, and the program goes on. *)
  Lemma alone_apart {A} (c : code) arg (k : Machine.res code obj -> P A) σ (Q : A -> state -> Prop) :
    steps c = true ->
    (forall σ1, finite σ -> rely σ σ1 ->
       finite σ1 /\
       quiet (Conforms.run known c arg) σ1 (fun r σ2 => guarantee σ σ1 σ2 /\ alone (k r) σ2 Q)) ->
    alone (Call c arg k) σ Q.
  Proof. apply total_apart. Qed.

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

  (** A method called by the name of one it overrides (a trait's member, called on an object of a class that
      has it): the function the object's class has for it is run, as when it is called by its own name. *)
  Lemma alone_overridden (s s' : sym) (on : val) (args : list val) cls d b (σ : state) Q :
    alone (Conforms.run known (Method s') (VList (on :: args))) σ Q ->
    class_of_object on = Some cls -> match on with VCode _ => False | _ => True end ->
    impl T cls s = Some d -> impl T cls s' = Some d -> Anf.fn_method u (def_sym d) = Some b ->
    alone (Conforms.run known (Method s) (VList (on :: args))) σ Q.
  Proof.
    intros H Hcls Hon Hs Hs' Hfn.
    replace (Conforms.run known (Method s) (VList (on :: args)))
      with (Conforms.run known (Method s') (VList (on :: args))); [exact H |].
    unfold Conforms.run. rewrite coded. cbn [Anf.bodies]. unfold Anf.member.
    destruct on; try contradiction; rewrite Hcls, Hs, Hs', Hfn; reflexivity.
  Qed.

  (** A value of an object's class called as a member: the field read. *)
  Lemma alone_value (s : sym) cls r name fields v (σ : state) Q :
    Anf.member T u s (VObj (Ref cls r)) [] = leave "" (Meaning.get_field (VObj (Ref cls r)) name) ->
    s_obj σ r = Some (cls, fields) -> plain fields name = Some v -> Q (inr v) σ ->
    alone (Conforms.run known (Method s) (VList [VObj (Ref cls r)])) σ Q.
  Proof.
    intros Hm Ho Hp HQ.
    replace (Conforms.run known (Method s) (VList [VObj (Ref cls r)])) with (Anf.member T u s (VObj (Ref cls r)) [])
      by (unfold Conforms.run; rewrite coded; reflexivity).
    rewrite Hm. unfold leave, Meaning.get_field, oop. cbn [pbind].
    eapply alone_read; [exact Ho | exact Hp |]. apply total_ret. exact HQ.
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

  (** A class's initialiser, run on an object just made. *)
  Lemma alone_init (cls : string) (this : val) (args : list val) b (σ : state) Q :
    Anf.fn_init u cls = Some b -> Meaning.captured this = oret [] ->
    alone (Iter (Anf.turn T) (Anf.initial (Some this) [] args b) (left "")) σ Q ->
    alone (Conforms.run known (Init cls) (VList (this :: args))) σ Q.
  Proof.
    intros Hfn Hcap H.
    replace (Conforms.run known (Init cls) (VList (this :: args)))
      with (leave "" (Anf.on_object T this args b))
      by (unfold Conforms.run; rewrite coded; cbn [Anf.bodies]; rewrite Hfn; reflexivity).
    unfold Anf.on_object, Prims.captured. rewrite Hcap.
    unfold left, leave, Anf.exec, obind, oret in *; cbn [pbind] in *; exact H.
  Qed.

  (** A class's initialiser, run on an object of a class written inside a method: among the variables the object
      was made among. *)
  Lemma alone_init_among (cls c : string) (r : nat) fields (sc : val) (args : list val) b (σ : state) Q :
    Anf.fn_init u cls = Some b -> Meaning.is_local c = true ->
    s_obj σ r = Some (c, fields) -> plain fields scope_field = Some sc ->
    alone (Iter (Anf.turn T) (Anf.initial (Some (VObj (Ref c r))) (val_scope sc) args b) (left "")) σ Q ->
    alone (Conforms.run known (Init cls) (VList (VObj (Ref c r) :: args))) σ Q.
  Proof.
    intros Hfn Hloc Ho Hp H.
    replace (Conforms.run known (Init cls) (VList (VObj (Ref c r) :: args)))
      with (leave "" (Anf.on_object T (VObj (Ref c r)) args b))
      by (unfold Conforms.run; rewrite coded; cbn [Anf.bodies]; rewrite Hfn; reflexivity).
    unfold Anf.on_object, Prims.captured, Meaning.captured. rewrite Hloc.
    unfold left, leave, Anf.exec, obind, oop, oret in *; cbn [pbind] in *.
    eapply alone_read; [exact Ho | exact Hp |]. cbn [pbind]. exact H.
  Qed.

  (** An argument passed by name, run. *)
  Lemma alone_thunk (s : sym) (sc : scope) (arg : val) b (σ : state) Q :
    Anf.fn_thunk u s = Some b ->
    alone (Iter (Anf.turn T) (Anf.initial None sc [] b) (left "")) σ Q ->
    alone (Conforms.run known (Thunk (Ident s) sc) arg) σ Q.
  Proof.
    intros Hfn H.
    replace (Conforms.run known (Thunk (Ident s) sc) arg) with (leave "" (Anf.exec T (Anf.initial None sc [] b)))
      by (unfold Conforms.run; rewrite coded; cbn [Anf.bodies]; rewrite Hfn; reflexivity).
    exact H.
  Qed.

End Alone.

(** ** With no others

    A call is run in place; two values are compared by what their comparison yields. *)

Section Quiet.

  Variable T : table.
  Variable known : classes.
  Variable t : tid.

  Abbreviation P := (Machine.P code obj).
  Abbreviation quiet := (total (Conforms.run known) t (others := no_others)).

  (** A call: the function the code has for it. *)
  Lemma alone_call {A} (c : code) arg (k : Machine.res code obj -> P A) σ (Q : A -> state -> Prop) :
    quiet (pbind (Conforms.run known c arg) k) σ Q -> quiet (Call c arg k) σ Q.
  Proof. apply total_call. Qed.

  (** Two objects of a class of the code compared, where they are not the same object: by the class's
      `equals`. *)
  Lemma alone_equals (c : string) (r1 r2 : nat) (d : tree) (σ : state) (R : bool -> state -> Prop) :
    Nat.eqb r1 r2 = false -> named T c "equals" = Some d ->
    quiet (Conforms.run known (Method (def_sym d)) (VList [VObj (Ref c r1); VObj (Ref c r2)])) σ
      (fun r σ' => exists b, r = inr (VBool b) /\ R b σ') ->
    yields (Conforms.run known) t (equal T (VObj (Ref c r1)) (VObj (Ref c r2))) σ R.
  Proof.
    intros Hne Hd H. unfold equal, same_place. rewrite Hne, Hd. cbn [andb]. unfold by_equals.
    apply yields_bind, total_call, total_bind. eapply total_wand; [exact H |].
    intros r σ' (b & -> & Hb). apply total_ret. apply yields_ret. exact Hb.
  Qed.

  (** An object of a class of the code compared with one of another class: by its class's `equals`. *)
  Lemma alone_equals_other (c c' : string) (r1 r2 : nat) (d : tree) (σ : state) (R : bool -> state -> Prop) :
    String.eqb c c' = false -> named T c "equals" = Some d ->
    quiet (Conforms.run known (Method (def_sym d)) (VList [VObj (Ref c r1); VObj (Ref c' r2)])) σ
      (fun r σ' => exists b, r = inr (VBool b) /\ R b σ') ->
    yields (Conforms.run known) t (equal T (VObj (Ref c r1)) (VObj (Ref c' r2))) σ R.
  Proof.
    intros Hne Hd H. unfold equal. rewrite Hne, Hd, Bool.andb_false_r. unfold by_equals.
    apply yields_bind, total_call, total_bind. eapply total_wand; [exact H |].
    intros r σ' (b & -> & Hb). apply total_ret. apply yields_ret. exact Hb.
  Qed.

  (** An object compared with itself. *)
  Lemma yields_equal_same (c : string) (r : nat) (σ : state) (R : bool -> state -> Prop) :
    R true σ -> yields (Conforms.run known) t (equal T (VObj (Ref c r)) (VObj (Ref c r))) σ R.
  Proof.
    intros H. unfold equal, same_place. rewrite Nat.eqb_refl, String.eqb_refl. apply yields_ret. exact H.
  Qed.

  (** Two objects compared, the first of a class with no `equals` of its own: whether they are one object. *)
  Lemma yields_equal_identity (c c' : string) (r1 r2 : nat) (σ : state) (R : bool -> state -> Prop) :
    named T c "equals" = None -> R (Nat.eqb r1 r2 && String.eqb c c') σ ->
    yields (Conforms.run known) t (equal T (VObj (Ref c r1)) (VObj (Ref c' r2))) σ R.
  Proof.
    intros Hd H. unfold equal, same_place.
    destruct (Nat.eqb r1 r2 && String.eqb c c') eqn:E; [apply yields_ret; exact H |].
    rewrite Hd. cbn [same_val]. unfold same_place. rewrite E, Hd. apply yields_ret. exact H.
  Qed.

  (** Two options compared, each of an object of a class with its own `equals`: as the two objects compare. *)
  Lemma yields_equal_some (c : string) (r1 r2 : nat) d (σ : state) (R : bool -> state -> Prop) :
    named T c "equals" = Some d ->
    yields (Conforms.run known) t (equal T (VObj (Ref c r1)) (VObj (Ref c r2))) σ R ->
    yields (Conforms.run known) t (equal T (Library.some (VObj (Ref c r1))) (Library.some (VObj (Ref c r2)))) σ R.
  Proof.
    intros Hd H. unfold equal in H. unfold equal, Library.some, vdata.
    cbn [same_val deep_equal String.eqb Ascii.eqb Bool.eqb Library.c_some] in *.
    rewrite String.eqb_refl, Hd in *. destruct (same_place r1 r2); cbn [andb] in *; [exact H |].
    apply yields_bind. eapply yields_wand; [exact H |]. intros [|] σ' HR; apply yields_ret; exact HR.
  Qed.

  (** Two values compared (`==`, `!=`): what their comparison yields, then what follows. *)
  Lemma alone_eq {A} (a b : val) (k : outcome val -> P A) (σ : state) (Q : A -> state -> Prop) :
    yields (Conforms.run known) t (equal T a b) σ (fun r σ' => quiet (k (Ok (VBool r))) σ' Q) ->
    quiet (pbind (Prims.eq_ T a b) k) σ Q.
  Proof.
    intros H. apply total_after. unfold Prims.eq_, Prims.truth. apply yields_bind.
    eapply yields_wand; [exact H |]. intros r σ' Hr. apply yields_ret. exact Hr.
  Qed.

  Lemma alone_ne {A} (a b : val) (k : outcome val -> P A) (σ : state) (Q : A -> state -> Prop) :
    yields (Conforms.run known) t (equal T a b) σ (fun r σ' => quiet (k (Ok (VBool (negb r)))) σ' Q) ->
    quiet (pbind (Prims.ne_ T a b) k) σ Q.
  Proof.
    intros H. apply total_after. unfold Prims.ne_, Prims.truth. apply yields_bind, yields_bind.
    eapply yields_wand; [exact H |]. intros r σ' Hr. apply yields_ret, yields_ret. exact Hr.
  Qed.

  Variable u : Anf.functions.
  Hypothesis coded : bodies known = Anf.bodies T u.

  (** A member without parameters called, by a name the code read does not settle, on an object whose class
      holds it as a value: the value is read. *)
  Lemma alone_val {A} owner name sig cls r targs (k : outcome val -> P A) x flags ty rhs c fields v (σ : state)
      (Q : A -> state -> Prop) :
    impl T cls (Member owner name sig) = None -> named T cls name = Some (ValDef x flags ty rhs) ->
    flagged "Module" flags = false -> flagged "Lazy" flags = false ->
    s_obj σ r = Some (c, fields) -> plain fields name = Some v ->
    quiet (k (Ok v)) σ Q ->
    quiet (pbind (Prims.call_override T (Member owner name sig) (VObj (Ref cls r)) targs []) k) σ Q.
  Proof.
    intros Himpl Hnamed Hmodule Hlazy Ho Hp H.
    unfold Prims.call_override, Meaning.implemented, Prims.val_member. rewrite Himpl, Hnamed, Hmodule.
    cbn [negb]. unfold Prims.call_method, Meaning.call_method, ocall. cbn [pbind].
    apply alone_call, total_bind.
    match goal with |- total _ _ ?p _ _ =>
      replace p with (Anf.member T u (Member owner name sig) (VObj (Ref cls r)) [])
        by (unfold Conforms.run; rewrite coded; reflexivity)
    end.
    assert (class_of_object (VObj (Ref cls r)) = Some cls) as Hcls by reflexivity.
    unfold Anf.member. rewrite Hcls, Himpl. lazy zeta beta iota. rewrite Hnamed.
    assert (quiet (leave "" (Meaning.get_field (VObj (Ref cls r)) name)) σ
      (fun res σ' => quiet (pbind (match res with inl e => Ret (Exc e) | inr w => Ret (Ok w) end) k) σ' Q)) as Hread.
    { unfold leave, Meaning.get_field, oop. cbn [pbind]. eapply alone_read; [exact Ho | exact Hp |].
      cbn [pbind]. apply total_ret. cbn [pbind]. exact H. }
    destruct rhs; [rewrite Hlazy |]; exact Hread.
  Qed.

End Quiet.

(** ** Going through a function

    A proof goes through a function as it runs: `alone_steps` to the operation it runs next, `alone_op` to what
    that operation is for the machine, the rule of each operation of the machine in it, and again. *)

(** A method called: its function, from its first step. The method the object's class has for the call and
    its function are computed. *)
Ltac alone_enter_of T known t u :=
  eapply (alone_method T known t u eq_refl);
    [reflexivity | reflexivity | exact I | vm_compute; reflexivity | reflexivity |].

(** A member that is a value of the object's class: what the object holds as it. *)
Ltac alone_field_of T known t u :=
  lazymatch goal with
  | |- total _ _ (Conforms.run _ (Method (Member _ ?n _)) _) _ _ =>
      eapply (alone_value T known t u eq_refl) with (name := n);
        [vm_compute; reflexivity | eassumption | eassumption |]
  end.

(** The steps that only move data, computed (`Walk.anf_skipped`), then the step after them: the goal is left at
    the operation the function runs next, or at what it gives. *)
Ltac alone_steps :=
  lazymatch goal with
  | |- total _ _ (Iter (Anf.turn ?T) ?c ?k) _ _ =>
      let skipped := anf_skipped T c in
      lazymatch skipped with
      | (true, ?c') =>
          apply (alone_stepped T _ _ 400);
          lazymatch goal with |- context [Anf.skip T 400 ?c0] => change (Anf.skip T 400 c0) with c' end;
          lazymatch goal with
          | |- @total ?i ?t ?o ?A ?p ?σ ?Q =>
              let p' := eval lazy beta iota zeta delta [Anf.stepped Anf.step Anf.step_eval Anf.step_cont Anf.run
                Anf.cont Anf.abort Anf.eval_atom Anf.eval_atoms Anf.eval_captures Anf.captured_scope
                Anf.eval_prim Anf.with_val Anf.with_vals Anf.with_exn Anf.with_join Anf.joined Anf.bound
                Anf.prim_atoms Anf.unbound forallb Anf.assoc Anf.c_env Anf.c_focus Anf.c_kont Anf.e_captured
                Anf.e_locals Anf.e_exns Anf.e_joins Value.lookup Prims.captured_value String.eqb Ascii.eqb
                Bool.eqb Nat.eqb length map app negb andb orb fst snd Anf.exec_prim] in p in
              change_no_check (@total i t o A p' σ Q)
          end
      end
  end.

(** The program an operation of a function is, computed to what it does first. Arithmetic, and what a proof
    is asked of a value, stay as they are. *)
Ltac alone_op :=
  lazymatch goal with
  | |- @total ?i ?t ?o ?A (pbind ?p ?f) ?σ ?Q =>
      let p' := eval lazy beta iota zeta delta -[Z.gtb Z.ltb Z.leb Z.geb Z.eqb Z.add Z.sub Z.mul Z.opp Z.div
        Z.modulo Z.pow wrap Meaning.implemented Meaning.held val_eqb Meaning.volatile Nat.eqb
        List.app List.rev] in p in
      change (@total i t o A (pbind p' f) σ Q); cbn [pbind List.app List.rev]
  end.

(** A call of the library on a value that is not known (a list a statement speaks of), given what it computes:
    the first goal is that the library's function gives `v` (by computing it, or by a fact about lists). *)
Ltac alone_library v := eapply alone_computes with (value := v).

(** A call, by what is proven of what it runs: the goal is left at what follows it. *)
Ltac alone_called lemma := apply alone_call, total_bind; eapply total_wand; [eapply lemma |].

(** A call by the name of a method the object's class overrides, by what is proven of the class's own method. *)
Ltac alone_called_as_of T known t u lemma :=
  apply alone_call, total_bind; eapply total_wand;
    [eapply (alone_overridden T known t u eq_refl);
       [eapply lemma | reflexivity | exact I | vm_compute; reflexivity | vm_compute; reflexivity | reflexivity] |].

(** A step among others (`Total.interference`). The others move first: the state they leave, with what is
    relied on of them (`Computes.relies`): the thread can go on from it, every object persists, the arguments
    are read as they were, the object is read, and what it is read as is as relied on. The goal is left at
    the call, with no others, from that state. *)
Ltac among_step :=
  lazymatch goal with
  | |- @total ?i ?t ?o ?A (Call ?c ?arg ?k) ?σ ?Q =>
      eapply alone_apart; [reflexivity |];
      let σ1 := fresh "σ" in let F := fresh "F" in let H := fresh "Hrely" in
      intros σ1 F H; lazy beta iota delta [rely Among.stepping relies] in H;
      let Hc := fresh "Hcallable" in let Hk := fresh "Hkept" in let Ha := fresh "Hargs" in
      let s1 := fresh "st" in let Hs := fresh "Hs" in let Hm := fresh "Hmoved" in
      destruct H as (Hc & Hk & Ha & s1 & Hs & Hm); split; [exact (proj1 (proj1 Hc)) |]
  end.

(** After the others moved: a field assigned once holds what it held (`Computes.persists`), so what an
    object's field is known to hold in the state they left is what it held. *)
Ltac among_kept Hkept :=
  repeat match goal with
    | Hr : s_obj ?σ ?r = Some (?cls, ?fs), Hr1 : s_obj ?σ1 ?r = Some (_, ?fs1),
      Hp : plain ?fs ?n = Some ?v, Hp1 : plain ?fs1 ?n = Some ?v1 |- _ =>
        lazymatch type of Hkept with persists _ (s_obj σ) (s_obj σ1) => idtac end;
        is_var v1;
        let E := fresh "E" in
        assert (v1 = v) as E
          by (eapply persists_plain; [exact Hkept | exact Hr | exact Hr1 | | exact Hp | exact Hp1]; vm_compute; reflexivity);
        subst v1
    end.

(** An object whose reading is known, in the state the others left: its place there, and what each of its
    fields assigned once holds, which is what it held. *)
Ltac among_carried Hkept :=
  repeat match goal with
    | Hr : s_obj ?σ ?r = Some (?cls, ?fs) |- _ =>
        lazymatch type of Hkept with
        | persists _ (s_obj σ) (s_obj ?σ1) =>
            lazymatch goal with
            | _ : s_obj σ1 r = Some _ |- _ => fail
            | _ => idtac
            end;
            let fs1 := fresh "fs" in let Hr1 := fresh "Hr" in let Hsame := fresh "Hsame" in
            destruct (Hkept r cls fs Hr) as (fs1 & Hr1 & Hsame);
            repeat match goal with
              | Hp : plain fs ?n = Some ?v |- _ =>
                  lazymatch goal with _ : plain fs1 n = Some _ |- _ => fail | _ => idtac end;
                  let Hp1 := fresh "Hp" in
                  assert (plain fs1 n = Some v) as Hp1 by (apply Hsame; [vm_compute; reflexivity | exact Hp])
              end;
            clear Hsame
        end
    end.

(** A step among others, from a state in which the object is read (`Hbefore`): the others have moved
    (`among_step`); what the object is read as is as relied on (`Hrelied`); it is read in the state they left
    (`Hleft`), and its reading there is taken apart; each field assigned once holds what it held, in it and in
    every object whose place is known. *)
Ltac among_moved Hbefore :=
  among_step;
  match goal with
  | Hm : forall st0, read _ (s_obj ?σ) _ = Some st0 -> _, Hk : persists _ (s_obj ?σ) (s_obj ?σ1),
    Hs : read _ (s_obj ?σ1) _ = Some _, Ha : read_params _ (s_obj ?σ1) _ = Some _ |- _ =>
      let HR := fresh "Hrelied" in let Hafter := fresh "Hleft" in
      pose proof (Hm _ Hbefore) as HR; clear Hm; pose proof Hs as Hafter;
      read_open Hs; among_kept Hk; among_carried Hk; read_args Ha; clear Hk
  end.

(** After a call that leaves the objects of every class but its own as they were (`Hframe`): each object whose
    place is known is there as it was. *)
Ltac alone_untouched Hframe :=
  repeat match goal with
    | Hr : s_obj ?σ ?r = Some (?cls, ?fs) |- _ =>
        lazymatch type of Hframe with
        | forall cs, _ -> agree cs (s_obj σ) (s_obj ?σ1) =>
            lazymatch goal with _ : s_obj σ1 r = Some _ |- _ => fail | _ => idtac end;
            let H := fresh "Hr" in
            assert (s_obj σ1 r = Some (cls, fs)) as H by (apply (Hframe [cls] eq_refl _ _ _ Hr); left; reflexivity)
        end
    end.

(** The call of a step, by the name of a method the object's class overrides, by what is proven of the class's
    own method: the goal is left at what is guaranteed of the step, and what follows it. *)
Ltac among_called_as_of T known t u lemma :=
  eapply total_wand;
    [eapply (alone_overridden T known t u eq_refl);
       [eapply lemma | reflexivity | exact I | vm_compute; reflexivity | vm_compute; reflexivity | reflexivity] |].

(** What is guaranteed of a step (`Computes.guarantees`): the object read before the others moved, as they
    left it and as the step leaves it. *)
Ltac among_guarantee := lazy beta iota delta [guarantee Among.stepping guarantees].

(** An object of a class of the code compared with one of another class, where the first's class has its own
    `equals`: that method, from its first step. Its end gives the truth value the comparison is. *)
Ltac alone_compare_of T known t u :=
  apply alone_eq; eapply (alone_equals_other T known t); [reflexivity | vm_compute; reflexivity |];
  alone_enter_of T known t u.

(** A call of a method of the code, run in place: from its first step. Its end is taken as `alone_end`. *)
Ltac alone_into_of T known t u := apply alone_call, total_bind; alone_enter_of T known t u.

(** A branch on a truth value that is not known: both ways. *)
Ltac alone_branch :=
  lazymatch goal with
  | |- total _ _ ?p _ _ =>
      lazymatch p with context [if ?b then Anf.Tau _ else _] => let E := fresh "E" in destruct b eqn:E end
  end.

(** A function's end: what its last step gives is what the call gives. *)
Ltac alone_end := unfold left, leave; cbn [pbind]; apply total_ret.

(** The end of the `equals` a comparison ran (`alone_compare`): the code goes on with the truth value it gave. *)
Ltac alone_compared := alone_end; eexists; split; [reflexivity |].

(** A value that is compared as data alone: it is known, and no object of the code. *)
Ltac alone_data v :=
  tryif is_var v then fail else
  lazymatch v with
  | VObj (Ref _ _) => fail
  | _ => idtac
  end.

(** What a list's function gives of a list that is not known is named, so that computing a step does not
    unfold it. *)
Ltac alone_name tm :=
  let z := fresh "vs" in remember tm as z; lazymatch goal with |- context [z] => idtac end.

Ltac alone_hide :=
  repeat lazymatch goal with
    | |- total _ _ ?p _ _ =>
        match p with
        | context [@List.app ?X ?a ?b] => first [is_var a | is_var b]; alone_name (@List.app X a b)
        | context [@List.map ?X ?Y ?g ?a] => is_var a; alone_name (@List.map X Y g a)
        | context [@List.filter ?X ?f ?a] => is_var a; alone_name (@List.filter X f a)
        | context [@List.find ?X ?f ?a] => is_var a; alone_name (@List.find X f a)
        | context [@List.existsb ?X ?f ?a] => is_var a; alone_name (@List.existsb X f a)
        | context [@List.fold_left ?X ?Y ?f ?a ?z] => is_var a; alone_name (@List.fold_left X Y f a z)
        end
    end.

(** What is known of an object's fields, after one of them is written: the fields apart from it. *)
Ltac alone_carried Ho :=
  repeat match goal with
    | Hp : plain ?fs ?m = Some ?v |- _ =>
        lazymatch type of Ho with
        | forall m', apart m' _ = true -> plain ?fs' m' = plain fs m' =>
            lazymatch goal with
            | _ : plain fs' m = Some _ |- _ => fail
            | _ => let Hn := fresh "Hp" in assert (plain fs' m = Some v) as Hn by (rewrite (Ho m eq_refl); exact Hp)
            end
        end
    end.

(** A field assigned, of an object that is known: the state after, the object in it, and its fields. *)
Ltac alone_assign_of T known t :=
  eapply (alone_write T known t); [vm_compute; reflexivity | eassumption | first [eassumption | reflexivity] |];
  let σ' := fresh "σ" in let fs := fresh "fs" in let Hput := fresh "Hput" in let Hp := fresh "Hp" in
  let Ho := fresh "Ho" in let Hr := fresh "Hr" in
  intros σ' fs Hput Hp Ho; pose proof (proj1 Hput) as Hr; alone_carried Ho; clear Ho.

(** What each field of an object just made holds. *)
Ltac alone_fields Hr :=
  lazymatch type of Hr with
  | _ = Some (_, ?fields) =>
      let rec go l :=
        lazymatch l with
        | (?n, ?v) :: ?rest =>
            let H := fresh "Hp" in try (assert (plain fields n = Some v) as H by reflexivity); go rest
        | _ => idtac
        end in
      go fields
  end.

(** An object of a class of the code made (`new`): the place it is at, the state once it is there, and its
    initialiser from its first step. *)
Ltac alone_make_of T known t u :=
  alone_op; apply alone_fresh;
  let r := fresh "r" in let σ' := fresh "σ" in let Hnone := fresh "Hnone" in let Hput := fresh "Hput" in
  let Hr := fresh "Hr" in
  intros r σ' Hnone Hput; pose proof (proj1 Hput) as Hr; alone_fields Hr; cbn [pbind];
  apply alone_call, total_bind; eapply (alone_init T known t u eq_refl); [reflexivity | reflexivity |].

(** The initialiser's end (`alone_make`): the code that made the object goes on, with the object. *)
Ltac alone_made := alone_end; lazy beta iota fix; cbn [pbind].

(** The initialiser of the class above, called from an initialiser: from its first step. Its end is taken as
    `alone_made`. *)
Ltac alone_parent_of T known t u :=
  apply alone_call, total_bind; eapply (alone_init T known t u eq_refl); [reflexivity | reflexivity |].

(** A method called on an object of a known class by a name the code read does not settle (a trait's member):
    the call is of the method the object's class has for it, reads the value the class holds under the name, or
    is of the library's where the class has neither. *)
Ltac alone_resolve :=
  lazymatch goal with
  | |- total _ _ (pbind (Prims.call_override ?T' ?s (VObj (Ref ?c ?r)) ?targs ?args) _) _ _ =>
      let d := eval vm_compute in (Meaning.implemented T' (VObj (Ref c r)) s) in
      lazymatch d with
      | Some _ =>
          change (Prims.call_override T' s (VObj (Ref c r)) targs args)
            with (Prims.call_method T' s (VObj (Ref c r)) args)
      | None =>
          let h := eval vm_compute in (Prims.val_member T' (VObj (Ref c r)) s args) in
          lazymatch h with
          | true =>
              eapply alone_val;
                [reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | reflexivity | reflexivity
                | eassumption | eassumption |]
          | false =>
              change (Prims.call_override T' s (VObj (Ref c r)) targs args)
                with (Prims.call_extern T' s (VObj (Ref c r)) targs args)
          end
      end
  end.

(** As far as the code goes by its own steps, by reads of fields that are known, by naming a module known to be
    initialised, by comparing an object with itself or two places that hold objects of different classes, and by
    finding what an object's class has for a method called by the name of one it overrides: the goal is left
    where a proof has something to say (a value to take apart, a call, a write, a list not known searched for a
    value). *)
Ltac alone_run :=
  repeat first
    [ match goal with E : Nat.eqb ?a ?b = _ |- context [Nat.eqb ?a ?b] => rewrite E end
    | progress alone_hide
    | alone_steps
    | lazymatch goal with
      | |- total _ _ (pbind (Prims.eq_ _ ?a ?b) _) _ _ => alone_data a; alone_data b; progress alone_op
      | |- total _ _ (pbind (Prims.ne_ _ ?a ?b) _) _ _ => alone_data a; alone_data b; progress alone_op
      | |- total _ _ (pbind (Prims.call_extern _ (Member _ "contains" _) (VList ?l) _ _) _) _ _ =>
          tryif is_var l then fail else (progress alone_op)
      | |- total _ _ (pbind (Prims.call_extern _ _ ?on _ ?args) _) _ _ =>
          tryif is_var on then fail
          else lazymatch args with context [VCode _] => fail | _ => progress alone_op end
      | |- total _ _ (pbind (Prims.call_override _ _ (VObj (Ref _ _)) _ _) _) _ _ => alone_resolve
      | |- total _ _ (pbind (Prims.set_field _ _ _ _) _) _ _ => fail
      | |- total _ _ (pbind (Prims.new_ _ _ _ _) _) _ _ => fail
      | _ => progress alone_op
      end
    | lazymatch goal with
      | |- total _ _ (Vis (ObjGet _ _) _) _ _ => eapply alone_read; [eassumption | eassumption |]; cbn [pbind]
      | |- total _ _ (Vis (Enter _ _ _) _) _ _ => eapply alone_entered; [eassumption | eassumption |]; cbn [pbind]
      | |- total _ _ (pbind (Prims.eq_ _ (VObj (Ref ?c ?r)) (VObj (Ref ?c ?r))) _) _ _ =>
          apply alone_eq, yields_equal_same
      | |- total _ _ (pbind (if Nat.eqb ?a ?b then ?x else ?y) _) _ _ =>
          let v := eval vm_compute in (Nat.eqb a b) in
          lazymatch v with
          | true => change (if Nat.eqb a b then x else y) with x
          | false => change (if Nat.eqb a b then x else y) with y
          end; cbn [pbind]
      end
    | match goal with
      | Ha : ?h ?a = Some (?c, _), Hb : ?h ?b = Some (?c', _) |- context [Nat.eqb ?a ?b] =>
          let E := fresh "E" in
          assert (Nat.eqb a b = false) as E
            by (apply Nat.eqb_neq; intros Eab; rewrite Eab in Ha; rewrite Ha in Hb; discriminate Hb);
          rewrite E
      end ].

(** ** The code, read from the goal

    The tactics above that end in `_of` are given the code: its table, what is known of its classes, the thread
    and its functions. A goal about generated code names all four: what runs each call is `Conforms.run known`,
    and `known` gives its bodies as `Anf.bodies T u`. The tactics below read them there, so a proof names none. *)

Ltac alone_code run k :=
  lazymatch run with
  | Conforms.run ?known =>
      let b := eval cbv beta iota delta [known bodies] in (bodies known) in
      lazymatch b with Anf.bodies ?T ?u => k T known u end
  | _ => let run' := eval red in run in alone_code run' k
  end.

Ltac alone_here k :=
  autounfold with frflow_code;
  lazymatch goal with
  | |- total ?run ?t _ _ _ => alone_code run ltac:(fun T known u => k T known t u)
  end.

Ltac alone_enter := alone_here ltac:(fun T known t u => alone_enter_of T known t u).
Ltac alone_field := alone_here ltac:(fun T known t u => alone_field_of T known t u).
Ltac alone_into := alone_here ltac:(fun T known t u => alone_into_of T known t u).
Ltac alone_compare := alone_here ltac:(fun T known t u => alone_compare_of T known t u).
Ltac alone_make := alone_here ltac:(fun T known t u => alone_make_of T known t u).
Ltac alone_parent := alone_here ltac:(fun T known t u => alone_parent_of T known t u).
Ltac alone_assign := alone_here ltac:(fun T known t u => alone_assign_of T known t).
Ltac alone_called_as lemma := alone_here ltac:(fun T known t u => alone_called_as_of T known t u lemma).
Ltac among_called_as lemma := alone_here ltac:(fun T known t u => among_called_as_of T known t u lemma).

(** An object of a class, whichever one it is. A statement about every object of a class takes one of these;
    where a value is expected it stands for the reference to it. *)
Record object (class : string) := Object { object_identity : nat }.
Arguments object_identity {class} _.
Definition object_value {class : string} (this : object class) : val := vref class (object_identity this).
Coercion object_value : object >-> val.
#[global] Hint Unfold object_value : frflow_code.

(** ** A call that only computes

    Most methods a proof goes through start no thread and wait for none, and many change nothing. Of such a call
    the thread that makes it and the state it is made from need not be named: whichever they are, the call ends,
    it has returned a value, and the state is as it was. `evaluates` says what holds of the value, `evaluates_to`
    which value it is. A call that changes the state, or that other threads act around, is stated with `total`,
    which names both. *)

Definition evaluates (run : code -> val -> Conforms.program) (method : sym) (receiver : val)
    (arguments : list val) (holds : val -> Prop) : Prop :=
  forall (thread : tid) (before : Machine.state code obj),
    total run thread (run (Method method) (VList (receiver :: arguments))) before
      (fun outcome after => exists value, outcome = inr value /\ holds value /\ after = before).

Definition evaluates_to (run : code -> val -> Conforms.program) (method : sym) (receiver : val)
    (arguments : list val) (result : val) : Prop :=
  forall (thread : tid) (before : Machine.state code obj),
    total run thread (run (Method method) (VList (receiver :: arguments))) before
      (fun outcome after => outcome = inr result /\ after = before).
