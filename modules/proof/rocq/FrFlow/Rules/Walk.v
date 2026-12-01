(** A call of the code from one moment to a later one.

    `conforms` gives, for a call of the code, the stage it is at before each moment (`follows`). Here that is
    said as a relation between moments (`steps`): the call goes from a stage to a later one by its own events,
    each the event of what its program does next (`takes_read`, `takes_outside`, `takes_method_call`, …), other
    events leaving it where it is. `method_steps` and `function_steps` say it of a call in an execution of the
    code. The rules a proof of a claim uses are built on these (`FrFlow.Rules.Logic`). *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Ascii Lia Classical_Prop ProofIrrelevanceFacts.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Equal FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Code.Outside FrFlow.Code.Conforms.
Require Export FrFlow.Code.Classes.
Require FrFlow.Scala.Jdk FrFlow.Code.Ir.
Import ListNotations.
Open Scope string_scope.

(** Two operations of one type that are the same are the same: from classical logic alone. *)
Module Irrelevance. Definition proof_irrelevance := Classical_Prop.proof_irrelevance. End Irrelevance.
Module Dependent := ProofIrrelevanceTheory Irrelevance.

(** ** The execution in which nothing happens is one of any code *)

Definition plain_val (x : Value) : option val :=
  match x with
  | Value_Unit_ => Some VUnit
  | Value_Bool_ P =>
      if excluded_middle_informative (P = (true = true)) then Some (VBool true)
      else if excluded_middle_informative (P = (false = true)) then Some (VBool false)
      else None
  | Value_Int_ z => Some (vint z)
  | Value_Str s => Some (vstr s)
  | Value_Reference _ => None
  | Value_Thrown cls => Some (VExn (made_exn cls))
  | Value_Null => Some vnull
  end.

Lemma truths_differ : (false = true) <> (true = true).
Proof. intros H. assert (false = true) as F by (rewrite H; reflexivity). discriminate F. Qed.

(** Two classes of what the JDK throws give two exceptions. *)
Lemma made_exn_one (a b : string) : made_exn a = made_exn b -> a = b.
Proof.
  unfold made_exn.
  repeat match goal with |- context [String.eqb ?x ?y] => destruct (String.eqb_spec x y) end;
    intros H; subst; try discriminate H; try reflexivity; injection H; auto.
Qed.

Lemma plain_one (x y : Value) (v : val) : plain_val x = Some v -> plain_val y = Some v -> x = y.
Proof.
  destruct x as [| P | z | s | r | c |], y as [| Q | z' | s' | r' | c' |]; cbn; try congruence;
    repeat match goal with |- context [excluded_middle_informative ?A] => destruct (excluded_middle_informative A) end;
    try congruence; intros H1 H2; rewrite <- H2 in H1; try discriminate H1; injection H1; intros;
    first [congruence | f_equal; apply made_exn_one; congruence].
Qed.

Definition plain_naming : naming.
Proof.
  refine (Naming plain_val (fun _ => "") eq_refl _ (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
    eq_refl plain_one _).
  - intros [|]; cbn.
    + destruct (excluded_middle_informative _) as [_ | n]; [reflexivity | exfalso; apply n; reflexivity].
    + destruct (excluded_middle_informative _) as [e | _]; [exfalso; exact (truths_differ e) |].
      destruct (excluded_middle_informative _) as [_ | n]; [reflexivity | exfalso; apply n; reflexivity].
  - intros [| P | z | s | r | cls |] c r'; cbn; try discriminate;
      repeat destruct (excluded_middle_informative _); discriminate.
Defined.

Lemma nothing_runs (T : table) (known : classes) : runs T known (fun _ => Event_Stutter).
Proof.
  exists plain_naming. repeat split.
  - intros i a inside s cls r d y ys H. discriminate H.
  - intros i a inside owner name signature c d ys H. discriminate H.
  - intros i a inside m c y ys H. discriminate H.
  - intros s cls r d y ys' _ _ _ _. discriminate H.
  - intros owner name signature c d _ _ _ _. discriminate H.
  - intros c y ys' _ _ _ _. discriminate H.
  - intros w b inside y cls hs H. discriminate H.
  - intros w w' b inside y cls hs b' inside' cls' hs' H. discriminate H.
  - intros k k' a called r r' spawns spawns' H. discriminate H.
  - intros k a called r spawns H. discriminate H.
  - intros i a inside cls c signature ys H. discriminate H.
  - intros w a inside cls c signature ys resp spawns H. discriminate H.
  - intros w a inside yo f y cls r H. discriminate H.
Qed.

Set Implicit Arguments.

(** ** Two references compared

    Whether two references are the same is decided where the first is no object of the code, whose class could
    say what `equals` is: they are the same value or they are not. *)
Lemma equal_identity (T : table) (a b : val) :
  identity a -> identity b -> (forall c r, a = vref c r -> False) -> equal T a b = oret (val_eqb a b).
Proof.
  intros Ha Hb Hplain.
  assert (forall x y : val, x <> y -> val_eqb x y = false) as Hne.
  { intros x y H. unfold val_eqb. destruct (val_eq_dec x y); [contradiction | reflexivity]. }
  destruct a as [| | ta | | oa | |]; try contradiction; destruct b as [| | tb | | ob | |]; try contradiction;
    try (destruct oa; try contradiction); try (destruct ob; try contradiction);
    try (exfalso; exact (Hplain _ _ eq_refl)); unfold equal; cbn;
    try (rewrite Hne by discriminate; reflexivity).
  all: unfold same_place;
    repeat match goal with |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y) as [-> | ?]; cbn end;
    repeat match goal with |- context [String.eqb ?x ?y] => destruct (String.eqb_spec x y) as [-> | ?]; cbn end;
    first [reflexivity | rewrite val_eqb_refl; reflexivity | rewrite Hne by congruence; reflexivity].
Qed.

(** Any value compared with a reference known by its identity that is no object of the code: it is that
    reference or it is not. *)
Lemma equal_to_identity (T : table) (a b : val) :
  identity b -> (forall c r, b = vref c r -> False) -> equal T a b = oret (val_eqb a b).
Proof.
  intros Hb Hplain.
  assert (forall x y : val, x <> y -> val_eqb x y = false) as Hne.
  { intros x y H. unfold val_eqb. destruct (val_eq_dec x y); [contradiction | reflexivity]. }
  destruct b as [| | tb | | ob | |]; try contradiction; try (destruct ob; try contradiction);
    try (exfalso; exact (Hplain _ _ eq_refl));
    destruct a as [| | ta | | oa | |]; try destruct oa; unfold equal; cbn;
    try (rewrite Hne by discriminate; reflexivity).
  all: unfold same_place;
    repeat match goal with |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y) as [-> | ?]; cbn end;
    repeat match goal with |- context [String.eqb ?x ?y] => destruct (String.eqb_spec x y) as [-> | ?]; cbn end;
    first [reflexivity | rewrite val_eqb_refl; reflexivity | rewrite Hne by congruence; reflexivity].
Qed.

Arguments equal_identity : clear implicits.
Arguments equal_to_identity : clear implicits.

(** Whether one of some values meets a test that is decided: decided (`some_of`, kept as it is where a program
    is computed). So is a value among those of a set that does not change, where the value is a reference known
    by its identity. *)
Definition some_of (f : val -> bool) (xs : list val) : bool := existsb f xs.

Lemma any_decided (p : val -> X bool) (f : val -> bool) (xs : list val) :
  (forall y, p y = oret (f y)) -> any p xs = oret (some_of f xs).
Proof.
  intros H. unfold some_of. induction xs as [| x rest IH]; [reflexivity |]. cbn. rewrite H. cbn.
  destruct (f x); [reflexivity | exact IH].
Qed.

(** A value compared with `null`: it is `null` or it is not, whatever it is. *)
Lemma equal_null (T : table) (v : val) : equal T v vnull = oret (val_eqb v vnull).
Proof.
  assert (forall w, w <> vnull -> val_eqb w vnull = false) as Hne.
  { intros w Hw. unfold val_eqb. destruct (val_eq_dec w vnull) as [E | _]; [destruct (Hw E) | reflexivity]. }
  destruct v as [| | | | o | |]; try (rewrite Hne by discriminate; reflexivity).
  destruct o; try (rewrite Hne by discriminate; reflexivity). rewrite val_eqb_refl. reflexivity.
Qed.

(** ** A function the code wrote, decided: the code has a statement for it *)
Definition among (known : classes) (c : code) : bool :=
  match c with
  | Fn _ _ _ | Thunk _ _ => match bodies known c with Some _ => true | None => false end
  | _ => false
  end.

Lemma written_function (known : classes) (c : code) : among known c = true -> written known c.
Proof.
  unfold among, written. destruct c as [d sc g | d sc | | |]; try discriminate.
  all: destruct (bodies known _); [intros _; discriminate | discriminate].
Qed.

(** A call of what is outside the code. *)
Definition outside_call {X : Type} (o : Machine.op code obj X) : Prop :=
  match o with ExtCall 0 _ _ => True | _ => False end.

Section Walk.

  Variable T : table.
  Variable known : classes.
  Variable N : naming.
  Variable history : Z -> Event.

  Abbreviation takes := (takes T known N).
  Abbreviation settles := (settles known).
  Abbreviation follows := (follows T known N history).

  (** ** What a program does next *)

  Lemma settles_vis X (o : Machine.op code obj X) k q : settles (Vis o k) q -> q = Vis o k.
  Proof. intros H. inversion H. reflexivity. Qed.

  Lemma settles_ret (x : res) q : settles (Ret x) q -> q = Ret x.
  Proof. intros H. inversion H. reflexivity. Qed.

  (** A call that no step with no event runs: neither an initialiser, nor an argument evaluated where it
      stands. *)
  Definition waits_to_be_called (c : code) (arg : val) : Prop :=
    match c, arg with Init _, _ => False | Thunk _ _, VList [] => False | _, _ => True end.

  Lemma settles_call c arg (k : res -> program) q :
    waits_to_be_called c arg -> settles (Call c arg k) q -> q = Call c arg k.
  Proof. intros Hc H. inversion H; subst; [reflexivity | contradiction | contradiction]. Qed.

  (** A function applied as a call is one. *)
  Lemma applied_call c arg : applied c arg -> waits_to_be_called c arg.
  Proof.
    unfold waits_to_be_called. destruct c; try exact (fun _ => I); try (intros []); intros Hc.
    destruct arg as [| | | | | | vs]; try exact I. destruct vs; [exact Hc | exact I].
  Qed.

  Lemma vis_same X (o o' : Machine.op code obj X) (k k' : X -> program) :
    Vis o k = Vis o' k' -> o = o' /\ k = k'.
  Proof.
    intros H. injection H. intros Hk Ho.
    apply Dependent.EqdepTheory.inj_pair2 in Ho. apply Dependent.EqdepTheory.inj_pair2 in Hk. auto.
  Qed.

  (** ** The event of each operation *)

  Lemma takes_ended a i w e st : takes a i w e Ended st -> False.
  Proof. intros H. inversion H. Qed.

  Lemma takes_waiting a i w e called typed k st :
    takes a i w e (Waiting called typed k) st ->
    exists r spawns x, e = Event_Respond a called r spawns /\ gives N r x /\ typed x /\ st = Running (k x).
  Proof. intros H. inversion H; subst. eauto 8. Qed.

  (** Each way a running call takes an event. *)
  Lemma takes_running a i w e p st :
    takes a i w e (Running p) st ->
    (exists X (o : Machine.op code obj X) k x,
       settles p (Vis o k) /\ op_event T known N a i o x e /\ st = Running (k x)) \/
    (exists m args k ys, settles p (Vis (ExtCall 0 m args) k) /\ Forall2 (names N) ys args /\
       e = Event_Invoke a (Some i) (Invocation_mk m ys) /\ st = Waiting w (returns known m) k) \/
    (exists m args k ys r spawns x, settles p (Vis (ExtCall 0 m args) k) /\ Forall2 (names N) ys args /\
       e = Event_Atomic a (Some i) (Invocation_mk m ys) r spawns /\ gives N r x /\ returns known m x /\
       st = Running (k x)) \/
    (exists s on args k ys, settles p (Call (Method s) (VList (on :: args)) k) /\
       Forall2 (names N) ys (receiver on ++ args) /\
       e = Event_Invoke a (Some i) (Invocation_mk (label_of s) ys) /\
       st = Waiting w (returns known (label_of s)) k) \/
    (exists c arg k m y ys, settles p (Call c arg k) /\ applied c arg /\ called_as c arg m /\
       names N y (VCode c) /\ Forall2 (names N) ys (arguments arg) /\
       e = Event_Invoke a (Some i) (Invocation_mk m (y :: ys)) /\ st = Waiting w (fun _ => True) k) \/
    (exists x r, settles p (Ret x) /\ e = Event_Respond a i r [] /\ gives N r x /\ st = Ended) \/
    (exists X (o : Machine.op code obj X) k, settles p (Vis o k) /\ unsaid o /\ st = Lost).
  Proof.
    intros H. inversion H; subst.
    - left. eauto 10.
    - right; left. eauto 10.
    - right; right; left. eauto 15.
    - right; right; right; left. eauto 10.
    - right; right; right; right; left. eauto 15.
    - right; right; right; right; right; left. eauto 10.
    - right; right; right; right; right; right. eauto 10.
  Qed.

  Lemma takes_ret a i w e (x : res) st :
    takes a i w e (Running (Ret x)) st -> exists r, e = Event_Respond a i r [] /\ gives N r x /\ st = Ended.
  Proof.
    intros H. apply takes_running in H as
      [(X & o & k & x0 & Hs & _) | [(m & args & k & ys & Hs & _) | [(m & args & k & ys & r & sp & x0 & Hs & _) |
      [(s & on & args & k & ys & Hs & _) | [(c & arg & k & m & y & ys & Hs & _) | [(x0 & r & Hs & He & Hg & ->) |
      (X & o & k & Hs & _)]]]]]]; apply settles_ret in Hs; try discriminate Hs.
    injection Hs. intros ->. eauto.
  Qed.

  Lemma takes_outside a i w e m args (k : res -> program) st :
    takes a i w e (Running (Vis (ExtCall 0 m args) k)) st ->
    exists ys, Forall2 (names N) ys args /\
      ((e = Event_Invoke a (Some i) (Invocation_mk m ys) /\ st = Waiting w (returns known m) k) \/
       (exists r spawns x, e = Event_Atomic a (Some i) (Invocation_mk m ys) r spawns /\ gives N r x /\
          returns known m x /\ st = Running (k x))).
  Proof.
    intros H. apply takes_running in H as
      [(X & o & k0 & x0 & Hs & Hop & _) | [(m0 & args0 & k0 & ys & Hs & Hn & -> & ->) |
      [(m0 & args0 & k0 & ys & r & sp & x0 & Hs & Hn & -> & Hg & Hr & ->) |
      [(s & on & args0 & k0 & ys & Hs & _) | [(c & arg & k0 & m0 & y & ys & Hs & _) | [(x0 & r & Hs & _) |
      (X & o & k0 & Hs & Hu & _)]]]]]]; apply settles_vis in Hs; try discriminate Hs.
    - exfalso. injection Hs. intros _ _ HX. subst X. apply vis_same in Hs as [Ho _]. subst o. exact Hop.
    - apply vis_same in Hs as [Ho ->]. injection Ho. intros -> ->. eauto 8.
    - apply vis_same in Hs as [Ho ->]. injection Ho. intros -> ->. eauto 12.
    - exfalso. injection Hs. intros _ _ HX. subst X. apply vis_same in Hs as [Ho _]. subst o. exact Hu.
  Qed.

  (** An operation on an object of the code: the event it is. *)
  Lemma takes_op_of a i w e X (o : Machine.op code obj X) (k : X -> program) st :
    ~ outside_call o -> ~ unsaid o ->
    takes a i w e (Running (Vis o k)) st -> exists x, op_event T known N a i o x e /\ st = Running (k x).
  Proof.
    intros Hext Hsaid H. apply takes_running in H as
      [(X0 & o0 & k0 & x0 & Hs & Hop & ->) | [(m0 & args0 & k0 & ys & Hs & _) |
      [(m0 & args0 & k0 & ys & r & sp & x0 & Hs & _) |
      [(s & on & args0 & k0 & ys & Hs & _) | [(c & arg & k0 & m0 & y & ys & Hs & _) | [(x0 & r & Hs & _) |
      (X0 & o0 & k0 & Hs & Hu & _)]]]]]]; apply settles_vis in Hs; try discriminate Hs.
    - injection Hs. intros _ _ HX. subst X0. apply vis_same in Hs as [Ho Hk]. subst o0 k0. eauto.
    - exfalso. injection Hs. intros _ _ HX. subst X. apply vis_same in Hs as [Ho _]. subst o. exact (Hext I).
    - exfalso. injection Hs. intros _ _ HX. subst X. apply vis_same in Hs as [Ho _]. subst o. exact (Hext I).
    - exfalso. injection Hs. intros _ _ HX. subst X0. apply vis_same in Hs as [Ho _]. subst o0. exact (Hsaid Hu).
  Qed.

  Lemma takes_read a i w e r f (k : exn + val -> program) st :
    takes a i w e (Running (Vis (ObjGet r f) k)) st ->
    exists v y yo, at_place N yo r /\ names N y v /\ field_typed T known (class_at N r) f v /\
      e = Event_Read a (Some i) yo (field_label T (class_at N r) f) y /\ st = Running (k (inr v)).
  Proof.
    intros H. apply takes_op_of in H as (x & (v & y & yo & -> & H) & ->);
      [| intros [] | intros []].
    destruct H as (? & ? & ? & ?). eauto 10.
  Qed.

  Lemma takes_method_call a i w e s on args (k : res -> program) st :
    takes a i w e (Running (Call (Method s) (VList (on :: args)) k)) st ->
    exists ys, Forall2 (names N) ys (receiver on ++ args) /\
      e = Event_Invoke a (Some i) (Invocation_mk (label_of s) ys) /\
       st = Waiting w (returns known (label_of s)) k.
  Proof.
    intros H. apply takes_running in H as
      [(X0 & o0 & k0 & x0 & Hs & _) | [(m0 & args0 & k0 & ys & Hs & _) |
      [(m0 & args0 & k0 & ys & r & sp & x0 & Hs & _) |
      [(s0 & on0 & args0 & k0 & ys & Hs & Hn & -> & ->) | [(c & arg & k0 & m0 & y & ys & Hs & Hc & _) |
      [(x0 & r & Hs & _) | (X0 & o0 & k0 & Hs & _)]]]]]]; (apply settles_call in Hs; [| exact I]); try discriminate Hs.
    - injection Hs. intros. subst. eauto.
    - exfalso. injection Hs. intros. subst. exact Hc.
  Qed.

  Lemma takes_function_call a i w e c arg (k : res -> program) st :
    applied c arg ->
    takes a i w e (Running (Call c arg k)) st ->
    exists m y ys, called_as c arg m /\ names N y (VCode c) /\ Forall2 (names N) ys (arguments arg) /\
      e = Event_Invoke a (Some i) (Invocation_mk m (y :: ys)) /\ st = Waiting w (fun _ => True) k.
  Proof using T N.
    intros Hc H. pose proof (applied_call c arg Hc) as Hi.
    apply takes_running in H as
      [(X0 & o0 & k0 & x0 & Hs & _) | [(m0 & args0 & k0 & ys & Hs & _) |
      [(m0 & args0 & k0 & ys & r & sp & x0 & Hs & _) |
      [(s0 & on0 & args0 & k0 & ys & Hs & _) | [(c0 & arg0 & k0 & m0 & y & ys & Hs & _ & Ha & Hy & Hys & -> & ->) |
      [(x0 & r & Hs & _) | (X0 & o0 & k0 & Hs & _)]]]]]]; (apply settles_call in Hs; [| exact Hi]); try discriminate Hs.
    - exfalso. injection Hs. intros. subst. exact Hc.
    - injection Hs. intros. subst. eauto 10.
  Qed.

  (** ** A call from one moment to a later one *)

  (** The call made at `i` by `a`, at the stage `st0` before the moment `w0`, is at `st` before `w`. *)
  Inductive steps (a : Value) (i : Z) : Z -> stage -> Z -> stage -> Prop :=
    | steps_here w st : steps a i w st w st
    | steps_other w0 st0 w st :
        ~ its st0 a i (history w0) -> steps a i (w0 + 1) st0 w st -> steps a i w0 st0 w st
    | steps_own w0 st0 st1 w st :
        its st0 a i (history w0) -> takes a i w0 (history w0) st0 st1 -> steps a i (w0 + 1) st1 w st ->
        steps a i w0 st0 w st.

  Lemma steps_later a i w0 st0 w st : steps a i w0 st0 w st -> w0 <= w.
  Proof. induction 1; lia. Qed.

  Lemma steps_more a i w0 st0 w st :
    steps a i w0 st0 w st ->
    (~ its st a i (history w) -> steps a i w0 st0 (w + 1) st) /\
    (forall st', its st a i (history w) -> takes a i w (history w) st st' -> steps a i w0 st0 (w + 1) st').
  Proof.
    induction 1 as [w st | w0 st0 w st Hn _ [IH1 IH2] | w0 st0 st1 w st Hi Ht _ [IH1 IH2]].
    - split; [intros Hn | intros st' Hi Ht].
      + apply steps_other; [exact Hn | apply steps_here].
      + eapply steps_own; [exact Hi | exact Ht | apply steps_here].
    - split; [intros Hn' | intros st' Hi Ht]; apply steps_other; auto.
    - split; [intros Hn' | intros st' Hi' Ht']; eapply steps_own; eauto.
  Qed.

  (** What `follows` gives: the call's stages, each reached from its start, and the step of each event of its
      own. *)
  Lemma follows_steps a i p :
    follows a i p -> exists at_ : Z -> stage,
      (forall w, direct a i (history w) -> i < w) /\
      (forall w, i < w -> steps a i (i + 1) (Running p) w (at_ w)) /\
      (forall w, i < w -> its (at_ w) a i (history w) -> takes a i w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros (Hbefore & _ & at_ & H0 & H). exists at_. split; [| split; [| intros w Hw; apply (H w Hw)]].
    { intros w Hd. destruct (Z_lt_le_dec i w) as [Hlt | Hle]; [exact Hlt | destruct (Hbefore w Hle Hd)]. }
    assert (forall n : nat, steps a i (i + 1) (Running p) (i + 1 + Z.of_nat n) (at_ (i + 1 + Z.of_nat n))) as Hn.
    { induction n as [| n IH].
      - replace (i + 1 + Z.of_nat 0) with (i + 1) by lia. rewrite H0. apply steps_here.
      - replace (i + 1 + Z.of_nat (S n)) with (i + 1 + Z.of_nat n + 1) by lia.
        destruct (H (i + 1 + Z.of_nat n) ltac:(lia)) as [Hown Hother].
        destruct (classic (its (at_ (i + 1 + Z.of_nat n)) a i (history (i + 1 + Z.of_nat n)))) as [Hi | Hi].
        + apply (proj2 (steps_more IH) _ Hi (Hown Hi)).
        + rewrite (Hother Hi). apply (proj1 (steps_more IH) Hi). }
    intros w Hw. specialize (Hn (Z.to_nat (w - (i + 1)))).
    replace (i + 1 + Z.of_nat (Z.to_nat (w - (i + 1)))) with w in Hn by lia. exact Hn.
  Qed.

  (** The call's next event of its own, if it has one before `w`. *)
  Lemma steps_next a i w0 st0 w st :
    steps a i w0 st0 w st ->
    (st = st0 /\ forall v, w0 <= v < w -> ~ its st0 a i (history v)) \/
    exists w1 st1, w0 <= w1 < w /\ (forall v, w0 <= v < w1 -> ~ its st0 a i (history v)) /\
      its st0 a i (history w1) /\ takes a i w1 (history w1) st0 st1 /\ steps a i (w1 + 1) st1 w st.
  Proof.
    induction 1 as [w st | w0 st0 w st Hn Hs IH | w0 st0 st1 w st Hi Ht Hs _].
    - left. split; [reflexivity | intros v Hv; lia].
    - destruct IH as [[-> Hq] | (w1 & st1 & Hw & Hq & Hi & Ht & Hrest)].
      + left. split; [reflexivity |]. intros v Hv. destruct (Z.eq_dec v w0) as [-> | Hne]; [exact Hn | apply Hq; lia].
      + right. exists w1, st1. repeat split; try lia; auto.
        intros v Hv. destruct (Z.eq_dec v w0) as [-> | Hne]; [exact Hn | apply Hq; lia].
    - right. exists w0, st1. pose proof (steps_later Hs). repeat split; try lia; auto.
  Qed.

  (** No event of the call's own from `w0` to `w`. *)
  Definition quiet (a : Value) (i w0 w : Z) : Prop := forall v, w0 <= v < w -> ~ direct a i (history v).

  (** No response to the call made at `called` from `w0` to `w`. *)
  Definition unanswered (a : Value) (called w0 w : Z) : Prop :=
    forall v r spawns, w0 <= v < w -> history v <> Event_Respond a called r spawns.

  Lemma steps_running a i w0 p w st :
    steps a i w0 (Running p) w st ->
    (st = Running p /\ quiet a i w0 w) \/
    exists w1 st1, w0 <= w1 < w /\ quiet a i w0 w1 /\ direct a i (history w1) /\
      takes a i w1 (history w1) (Running p) st1 /\ steps a i (w1 + 1) st1 w st.
  Proof.
    intros H. apply steps_next in H as [[-> Hq] | (w1 & st1 & Hw & Hq & [Hi | []] & Ht & H)].
    - left. split; [reflexivity |]. intros v Hv Hd. apply (Hq v Hv). left. exact Hd.
    - right. exists w1, st1. repeat split; try lia; auto. intros v Hv Hd. apply (Hq v Hv). left. exact Hd.
  Qed.

  Lemma steps_waiting a i w0 called typed k w st :
    steps a i w0 (Waiting called typed k) w st ->
    (st = Waiting called typed k /\ quiet a i w0 w /\ unanswered a called w0 w) \/
    exists w1 r spawns x, w0 <= w1 < w /\ quiet a i w0 w1 /\ unanswered a called w0 w1 /\
      history w1 = Event_Respond a called r spawns /\ gives N r x /\ typed x /\
      steps a i (w1 + 1) (Running (k x)) w st.
  Proof.
    assert (forall w', (forall v, w0 <= v < w' -> ~ its (Waiting called typed k) a i (history v)) ->
      quiet a i w0 w' /\ unanswered a called w0 w') as Hquiet.
    { intros w' Hq. split.
      - intros v Hv Hd. apply (Hq v Hv). left. exact Hd.
      - intros v r sp Hv He. apply (Hq v Hv). right. rewrite He. cbn. auto. }
    intros H. apply steps_next in H as [[-> Hq] | (w1 & st1 & Hw & Hq & _ & Ht & H)].
    - left. destruct (Hquiet w Hq). auto.
    - right. apply takes_waiting in Ht as (r & sp & x & He & Hg & Hty & ->). destruct (Hquiet w1 Hq).
      exists w1, r, sp, x. repeat split; try lia; auto.
  Qed.

  (** A call that has ended makes no event of its own. *)
  Lemma steps_ended a i w0 w st : steps a i w0 Ended w st -> st = Ended /\ quiet a i w0 w.
  Proof.
    intros H. apply steps_next in H as [[-> Hq] | (w1 & st1 & _ & _ & _ & Ht & _)].
    - split; [reflexivity |]. intros v Hv Hd. apply (Hq v Hv). left. exact Hd.
    - exfalso. exact (takes_ended Ht).
  Qed.

  (** ** A call made inside the call, and the call's end *)

  (** A call inside the call made at `i`, made at `w1` and responded to with `r` before `w2`: by an event made
      and responded to at once, or by a response to it. *)
  Definition done_inside (a : Value) (i : Z) (m : string) (ys : list Value) (w1 : Z) (r : Response) (w2 : Z) : Prop :=
    (exists spawns, history w1 = Event_Atomic a (Some i) (Invocation_mk m ys) r spawns /\ w2 = w1 + 1) \/
    (history w1 = Event_Invoke a (Some i) (Invocation_mk m ys) /\ w1 < w2 - 1 /\
       exists spawns, history (w2 - 1) = Event_Respond a w1 r spawns).

  (** The call's end: its response is what its program gave, and it makes no event after. *)
  Lemma step_ret a i w0 (x : res) w st :
    steps a i w0 (Running (Ret x)) w st ->
    (st = Running (Ret x) /\ quiet a i w0 w) \/
    exists w1 r, w0 <= w1 < w /\ quiet a i w0 w1 /\ history w1 = Event_Respond a i r [] /\ gives N r x /\
      st = Ended /\ quiet a i (w1 + 1) w.
  Proof.
    intros H. apply steps_running in H as [H | (w1 & st1 & Hw & Hq & _ & Ht & H)]; [left; exact H | right].
    apply takes_ret in Ht as (r & He & Hg & ->). apply steps_ended in H as [-> Hq2]. exists w1, r. auto 10.
  Qed.

  (** ** Values of the execution that are data *)

  (** A truth value of the execution is the code's: true where it holds. *)
  Lemma bool_named (P : Prop) (b : bool) : names N (Value_Bool_ P) (VBool b) -> (P <-> b = true).
  Proof. intros H. pose proof (one_name N _ _ _ H (of_bool N b)) as E. injection E as ->. tauto. Qed.

  Lemma named_bool y (b : bool) : names N y (VBool b) -> y = Value_Bool_ (if b then True else False).
  Proof.
    intros H. rewrite (one_name N y _ _ H (of_bool N b)). f_equal. apply propositional_extensionality.
    destruct b; split; intros; [exact I | reflexivity | discriminate | contradiction].
  Qed.

  Lemma at_place_of y c r : names N y (vref c r) -> class_at N r = c /\ at_place N y r.
  Proof. intros H. pose proof (ref_class N _ _ _ H) as E. split; [exact E |]. unfold at_place. rewrite E. exact H. Qed.

  (** ** The calls of the code in an execution of it *)

  Hypothesis conformed : conforms T known N history.

  (** A call of a method on an object of the code: its arguments; that its own events come after it; its
      stages, each reached from its start; and the step of each event of its own. *)
  Lemma method_steps a inside s cls r d y ys from :
    history from = Event_Invoke a inside (Invocation_mk (label_of s) (y :: ys)) ->
    names N y (vref cls r) -> impl T cls s = Some d ->
    exists args (at_ : Z -> stage), Forall2 (names N) ys args /\ passed known d args /\
      (forall w, direct a from (history w) -> from < w) /\
      (forall w, from < w ->
        steps a from (from + 1) (Running (run known (Method s) (VList (vref cls r :: args)))) w (at_ w)) /\
      (forall w, from < w -> its (at_ w) a from (history w) -> takes a from w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros He Hy Hd. destruct (proj1 conformed _ _ _ _ _ _ _ _ _ He Hy Hd) as (args & Hys & Hp & Hf).
    apply follows_steps in Hf as (at_ & H0 & H1 & H2). exists args, at_. auto.
  Qed.

  (** A call of a method of an object of the code that is alone of its class: a package's, a companion's. *)
  Lemma module_steps a inside owner name signature c d ys from :
    history from = Event_Invoke a inside (Invocation_mk (label owner name signature) ys) ->
    class_of T owner = Some c -> is_module c = true -> module_at T owner = None ->
    impl T owner (Member owner name signature) = Some d ->
    exists args (at_ : Z -> stage), Forall2 (names N) ys args /\ passed known d args /\
      (forall w, direct a from (history w) -> from < w) /\
      (forall w, from < w -> steps a from (from + 1)
        (Running (run known (Method (Member owner name signature)) (VList (module_val T owner :: args)))) w (at_ w)) /\
      (forall w, from < w -> its (at_ w) a from (history w) -> takes a from w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros He Hc Hm Ha Hd.
    destruct (proj1 (proj2 conformed) _ _ _ _ _ _ _ _ _ He Hc Hm Ha Hd) as (args & Hys & Hp & Hf).
    apply follows_steps in Hf as (at_ & H0 & H1 & H2). exists args, at_. auto.
  Qed.

  (** A call of such a method makes no event of its own once it has responded. *)
  Lemma module_over a inside owner name signature c d ys from k w resp spawns :
    history from = Event_Invoke a inside (Invocation_mk (label owner name signature) ys) ->
    class_of T owner = Some c -> is_module c = true -> module_at T owner = None ->
    impl T owner (Member owner name signature) = Some d ->
    history k = Event_Respond a from resp spawns -> k < w -> ~ direct a from (history w).
  Proof.
    intros He Hc Hm Ha Hd Hk Hlt.
    destruct (proj1 (proj2 conformed) _ _ _ _ _ _ _ _ _ He Hc Hm Ha Hd) as (args & _ & _ & Hf).
    exact (proj1 (proj2 Hf) _ _ _ _ Hk Hlt).
  Qed.

  (** A call of such a method is no event made and responded to at once. *)
  Lemma module_not_atomic w a inside owner name signature c d ys resp spawns :
    history w = Event_Atomic a inside (Invocation_mk (label owner name signature) ys) resp spawns ->
    class_of T owner = Some c -> is_module c = true -> impl T owner (Member owner name signature) = Some d ->
    False.
  Proof.
    intros He Hc Hm Hd.
    exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 conformed))) _ _ _ _ _ _ _ He)) owner name signature c d
      eq_refl Hc Hm Hd).
  Qed.

  (** A call of a method of the code makes no event of its own once it has responded. *)
  Lemma method_over a inside s cls r d y ys from k w resp spawns :
    history from = Event_Invoke a inside (Invocation_mk (label_of s) (y :: ys)) ->
    names N y (vref cls r) -> impl T cls s = Some d ->
    history k = Event_Respond a from resp spawns -> k < w -> ~ direct a from (history w).
  Proof.
    intros He Hy Hd Hk Hlt. destruct (proj1 conformed _ _ _ _ _ _ _ _ _ He Hy Hd) as (args & _ & _ & Hf).
    exact (proj1 (proj2 Hf) _ _ _ _ Hk Hlt).
  Qed.

  (** A call of a function the code wrote. *)
  Lemma function_steps a inside m c y ys from :
    history from = Event_Invoke a inside (Invocation_mk m (y :: ys)) ->
    applies known m = true -> names N y (VCode c) -> written known c ->
    exists args (at_ : Z -> stage), Forall2 (names N) ys args /\ given known c args /\
      (forall w, direct a from (history w) -> from < w) /\
      (forall w, from < w -> steps a from (from + 1) (Running (run known c (VList args))) w (at_ w)) /\
      (forall w, from < w -> its (at_ w) a from (history w) -> takes a from w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros He Hm Hy Hw.
    destruct (proj1 (proj2 (proj2 conformed)) _ _ _ _ _ _ _ He Hm Hy Hw) as (args & Hys & Hg & Hf).
    apply follows_steps in Hf as (at_ & H0 & H1 & H2). exists args, at_. auto.
  Qed.

  (** A call of a function the code wrote makes no event of its own once it has responded. *)
  Lemma function_over a inside m c y ys from k w resp spawns :
    history from = Event_Invoke a inside (Invocation_mk m (y :: ys)) ->
    applies known m = true -> names N y (VCode c) -> written known c ->
    history k = Event_Respond a from resp spawns -> k < w -> ~ direct a from (history w).
  Proof.
    intros He Hm Hy Hw Hk Hlt.
    destruct (proj1 (proj2 (proj2 conformed)) _ _ _ _ _ _ _ He Hm Hy Hw) as (args & _ & _ & Hf).
    exact (proj1 (proj2 Hf) _ _ _ _ Hk Hlt).
  Qed.

  (** A call of the constructor of a class of the code, from outside it. *)
  Lemma constructor_steps a inside cls c signature ys from :
    history from = Event_Invoke a inside (Invocation_mk (label cls "<init>" signature) ys) ->
    class_of T cls = Some c -> is_module c = false ->
    exists args (at_ : Z -> stage), Forall2 (names N) ys args /\
      match class_ctor c with Some ctor => passed known ctor args | None => True end /\
      (forall w, direct a from (history w) -> from < w) /\
      (forall w, from < w -> steps a from (from + 1) (Running (constructs T cls args)) w (at_ w)) /\
      (forall w, from < w -> its (at_ w) a from (history w) -> takes a from w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros He Hc Hm.
    destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 conformed))))))) _ _ _ _ _ _ _ He Hc Hm)
      as (args & Hys & Hp & Hf).
    apply follows_steps in Hf as (at_ & H0 & H1 & H2). exists args, at_. auto.
  Qed.

  (** A call of such a constructor makes no event of its own once it has responded. *)
  Lemma constructor_over a inside cls c signature ys from k w resp spawns :
    history from = Event_Invoke a inside (Invocation_mk (label cls "<init>" signature) ys) ->
    class_of T cls = Some c -> is_module c = false ->
    history k = Event_Respond a from resp spawns -> k < w -> ~ direct a from (history w).
  Proof.
    intros He Hc Hm Hk Hlt.
    destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 conformed))))))) _ _ _ _ _ _ _ He Hc Hm)
      as (args & _ & _ & Hf).
    exact (proj1 (proj2 Hf) _ _ _ _ Hk Hlt).
  Qed.

  Lemma constructor_not_atomic w a inside cls c signature ys resp spawns :
    history w = Event_Atomic a inside (Invocation_mk (label cls "<init>" signature) ys) resp spawns ->
    class_of T cls = Some c -> is_module c = false -> False.
  Proof.
    exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 conformed))))))) w a inside cls c signature ys _ _).
  Qed.

  (** A call of a method of the code is no event made and responded to at once. *)
  Lemma method_not_atomic w a inside s cls r d y ys resp spawns :
    history w = Event_Atomic a inside (Invocation_mk (label_of s) (y :: ys)) resp spawns ->
    names N y (vref cls r) -> impl T cls s = Some d -> False.
  Proof.
    intros He Hy Hd.
    exact (proj1 (proj1 (proj2 (proj2 (proj2 conformed))) _ _ _ _ _ _ _ He) s cls r d y ys eq_refl eq_refl Hy Hd).
  Qed.

  (** A call of a function the code wrote is no event made and responded to at once. *)
  Lemma function_not_atomic w a inside m c y ys resp spawns :
    history w = Event_Atomic a inside (Invocation_mk m (y :: ys)) resp spawns ->
    applies known m = true -> names N y (VCode c) -> written known c -> False.
  Proof.
    intros He Hm Hy Hw.
    exact (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 conformed))) _ _ _ _ _ _ _ He)) c y ys Hm eq_refl Hy Hw).
  Qed.

  (** A field read of the object a value names is a read of that value's object, of its class. *)
  Lemma read_place y c r yo : names N y (vref c r) -> at_place N yo r -> yo = y /\ class_at N r = c.
  Proof.
    intros Hy Hyo. destruct (at_place_of Hy) as [Hc Hp]. split; [| exact Hc]. exact (one_name N _ _ _ Hyo Hp).
  Qed.

  (** An object the execution says is made is an object of the code, of its class. *)
  Lemma made_named w b inside y cls hs :
    history w = Event_Make b inside y cls hs -> exists r, names N y (vref cls r).
  Proof. intros H. exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 conformed))))) _ _ _ _ _ _ H). Qed.

  (** A call is responded to at one moment. *)
  Lemma responded_once k k' a called r r' spawns spawns' :
    history k = Event_Respond a called r spawns -> history k' = Event_Respond a called r' spawns' -> k = k'.
  Proof.
    exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 conformed)))))) k k' a called r r' spawns spawns').
  Qed.

  (** A call is responded to after it is made. *)
  Lemma responded_after k a called r spawns : history k = Event_Respond a called r spawns -> called < k.
  Proof. exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 conformed)))))) k a called r spawns). Qed.

  (** An object is made at one moment. *)
  Lemma made_at_one w w' b inside y cls hs b' inside' cls' hs' :
    history w = Event_Make b inside y cls hs -> history w' = Event_Make b' inside' y cls' hs' -> w = w'.
  Proof.
    exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 conformed))))) w w' b inside y cls hs b' inside' cls' hs').
  Qed.

  (** Two reads a thread makes of a variable that it alone made and writes, with no write of it between them,
      find the same. *)
  Lemma reads_agree a yo cls r f w1 w2 ins1 ins2 y1 y2 :
    history w1 = Event_Read a ins1 yo f y1 -> history w2 = Event_Read a ins2 yo f y2 -> w1 <= w2 ->
    names N yo (vref cls r) -> is_var cls = true ->
    (forall k b ins cls' hs, history k = Event_Make b ins yo cls' hs -> b = a) ->
    (forall k b ins f' y', history k = Event_Write b ins yo f' y' -> b = a) ->
    (forall k ins y', w1 < k -> k < w2 -> history k <> Event_Write a ins yo f y') ->
    y1 = y2.
  Proof.
    intros H1 H2 Hle Hyo Hvar Hmakes Hwrites Hnone.
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 conformed))))))) as Hold.
    destruct (Hold _ _ _ _ _ _ _ _ H1 Hyo Hvar Hmakes Hwrites)
      as [(k1 & i1 & Hk1 & Hw1 & Hlast1) | [Hno1 (k1 & b1 & i1 & c1 & Hm1)]];
      destruct (Hold _ _ _ _ _ _ _ _ H2 Hyo Hvar Hmakes Hwrites)
        as [(k2 & i2 & Hk2 & Hw2 & Hlast2) | [Hno2 (k2 & b2 & i2 & c2 & Hm2)]].
    - assert (k1 = k2) as ->.
      { destruct (Z.lt_trichotomy k1 k2) as [Hlt | [E | Hgt]]; [exfalso | exact E | exfalso].
        - destruct (Z.lt_trichotomy k2 w1) as [Hb | [E | Ha]].
          + exact (Hlast1 k2 a i2 y2 Hlt Hb Hw2).
          + subst k2. rewrite H1 in Hw2. discriminate Hw2.
          + exact (Hnone k2 i2 y2 Ha Hk2 Hw2).
        - exact (Hlast2 k1 a i1 y1 Hgt ltac:(lia) Hw1). }
      rewrite Hw1 in Hw2. injection Hw2. auto.
    - exfalso. exact (Hno2 k1 a i1 y1 ltac:(lia) Hw1).
    - exfalso. destruct (Z.lt_trichotomy k2 w1) as [Hb | [E | Ha]].
      + exact (Hno1 k2 a i2 y2 Hb Hw2).
      + subst k2. rewrite H1 in Hw2. discriminate Hw2.
      + exact (Hnone k2 i2 y2 Ha Hk2 Hw2).
    - pose proof (made_at_one Hm1 Hm2) as E. subst k2. rewrite Hm1 in Hm2. injection Hm2. auto.
  Qed.

End Walk.

Arguments method_steps {T known N history} conformed {a inside} s {cls r d y ys from} _ _ _.
Arguments module_steps {T known N history} conformed {a inside} owner name signature {c d ys from}
  _ _ _ _ _.
Arguments module_over {T known N history} conformed {a inside} owner name signature
  {c d ys from k w resp spawns} _ _ _ _ _ _ _.
Arguments module_not_atomic {T known N history} conformed {w a inside} owner name signature
  {c d ys resp spawns} _ _ _ _.
Arguments method_not_atomic {T known N history} conformed {w a inside} s {cls r d y ys resp spawns} _ _ _.
Arguments function_steps {T known N history} conformed {a inside m c y ys from} _ _ _ _.
Arguments constructor_steps {T known N history} conformed {a inside} cls {c} signature {ys from} _ _ _.
Arguments constructor_not_atomic {T known N history} conformed {w a inside} cls {c} signature
  {ys resp spawns} _ _ _.
Arguments made_at_one {T known N history} conformed {w w' b inside y cls hs b' inside' cls' hs'} _ _.
Arguments reads_agree {T known N history} conformed {a yo cls r f w1 w2 ins1 ins2 y1 y2} _ _ _ _ _ _ _ _.
Arguments made_named {T known N history} conformed {w b inside y cls hs} _.
Arguments responded_once {T known N history} conformed {k k' a called r r' spawns spawns'} _ _.
Arguments responded_after {T known N history} conformed {k a called r spawns} _.
Arguments method_over {T known N history} conformed {a inside} s {cls r d y ys from k w resp spawns} _ _ _ _ _.
Arguments function_over {T known N history} conformed {a inside m c y ys from k w resp spawns} _ _ _ _ _ _.
Arguments function_not_atomic {T known N history} conformed {w a inside m c y ys resp spawns} _ _ _ _.

(** ** The steps of code, computed *)

(** A configuration of code written out: every definition it is made of unfolded, but those a walk is asked
    about (`meets_answer`) and arithmetic, so that a value that is not known stays the term it is. *)
Ltac ir_whole c :=
  eval lazy beta iota zeta delta -[implemented held equal val_eqb Jdk.as_exn any some_of receiver wrap
    Z.add Z.sub Z.mul Z.opp Z.div Z.modulo Z.pow Z.gtb Z.ltb Z.leb Z.geb Z.eqb] in c.

(** The steps of code that only move data, computed from a configuration written out: nothing but what such a
    step is made of is unfolded. *)
Ltac ir_skip T c :=
  eval lazy beta iota zeta delta [Ir.skip Ir.silent Ir.step Ir.step_code Ir.step_back Ir.step_lazy Ir.run
    Ir.back Ir.lost Ir.aval Ir.avals Ir.akept Ir.kept_scope Ir.ready Ir.with_val Ir.with_vals Ir.with_exn
    Ir.with_share Ir.assoc Ir.c_env Ir.c_focus Ir.c_kont Ir.e_sc Ir.e_args Ir.e_vals Ir.e_exns Ir.e_shares
    lookup Prims.found p_lazy String.eqb Ascii.eqb Bool.eqb Nat.eqb length map app negb andb orb fst snd]
    in (Ir.skip T 400%nat c).

(** Whether a result is known to be a value, an exception or a jump. *)
Ltac ir_decided o :=
  lazymatch o with
  | Ok _ => constr:(true)
  | Exc _ => constr:(true)
  | Brk _ _ => constr:(true)
  | _ => constr:(false)
  end.

(** Whether a configuration is written out as far as the steps that only move data read it: what it is at is
    known, and a result it hands back is known to be a value, an exception or a jump. *)
Ltac ir_known c :=
  let moves := eval lazy beta iota zeta delta [Ir.silent] in (Ir.silent c) in
  lazymatch moves with
  | true => lazymatch c with Ir.Config _ (Ir.Back ?o) _ => ir_decided o | _ => constr:(true) end
  | false => constr:(true)
  | _ => constr:(false)
  end.

(** A configuration after its steps that only move data, with `true`; or, where it is not known what it is at,
    the configuration written out, with `false`. A configuration that is written out already, and a result
    handed back to code that is, are taken as they are: the walk does not go through them again. *)
Ltac ir_skipped T c :=
  let c0 := eval lazy head beta iota zeta in c in
  let written :=
    lazymatch c0 with
    | Ir.Config _ _ _ => ir_known c0
    | _ => constr:(false)
    end in
  lazymatch written with
  | true => let c' := ir_skip T c0 in constr:((true, c'))
  | false =>
      lazymatch c0 with
      | Ir.back ?r ?o ?K =>
          let o' := ir_whole o in
          let known := ir_decided o' in
          lazymatch known with
          | true => let c' := ir_skip T (Ir.back r o' K) in constr:((true, c'))
          | false => constr:((false, Ir.back r o' K))
          end
      | Ir.run _ _ _ => let c' := ir_skip T c0 in constr:((true, c'))
      | _ =>
          let c1 := ir_whole c in
          lazymatch c1 with
          | Ir.Config _ _ _ =>
              let known := ir_known c1 in
              lazymatch known with
              | true => let c' := ir_skip T c1 in constr:((true, c'))
              | false => constr:((false, c1))
              end
          | _ => constr:((false, c1))
          end
      end
  end.
