(** A program run by one thread, alone: it ends, and what it ends with.

    `ends p σ Q`: the program `p`, run from the state `σ` by a thread with no other thread taking a step, ends
    whatever its operations give, and what it gives with the state it leaves meets `Q`. It is total
    correctness: every operation the program reaches can take a step, and every step it can take leads to an
    end that meets `Q`. An operation with no meaning in the state it is reached in may give anything, so a
    program that reaches one does not end in this sense.

    From it, of a thread's whole program: every run of the machine to the thread's end meets `Q` (`ends_all`),
    and there is such a run (`ends_some`).

    The rules are those of a monad's programs: a result (`ends_ret`), an operation of the machine
    (`ends_vis`), a turn of a loop (`ends_iter`), a call (`ends_call`), and one program after another
    (`ends_bind`). *)

From Stdlib Require Import String List FunctionalExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Value.
Import ListNotations.

(** No call is named by its label alone here: the code is run whole. *)
Definition unnamed : string -> list val -> option (Machine.P code obj (Machine.res code obj)) := fun _ _ => None.

Section Total.

  Variable interp : code -> val -> Machine.P code obj (Machine.res code obj).
  Variable t : tid.

  Abbreviation state := (Machine.state code obj).
  Abbreviation P := (Machine.P code obj).
  Abbreviation res := (Machine.res code obj).

  Inductive ends {A : Type} : P A -> state -> (A -> state -> Prop) -> Prop :=
    | ends_ret a σ (Q : A -> state -> Prop) : Q a σ -> ends (Ret a) σ Q
    | ends_vis X (o : Machine.op code obj X) (k : X -> P A) σ (Q : A -> state -> Prop) :
        (exists x σ', opstep t o σ x σ') ->
        forked interp σ o = [] ->
        (forall x σ', opstep t o σ x σ' -> ends (k x) σ' Q) ->
        ends (Vis o k) σ Q
    | ends_iter S B (body : S -> P (S + B)) s (k : B -> P A) σ (Q : A -> state -> Prop) :
        ends (unfold_iter body s k) σ Q -> ends (Iter body s k) σ Q
    | ends_call c arg (k : res -> P A) σ (Q : A -> state -> Prop) :
        ends (pbind (interp c arg) k) σ Q -> ends (Call c arg k) σ Q.

  Lemma ends_wand {A} (p : P A) σ (Q Q' : A -> state -> Prop) :
    ends p σ Q -> (forall a σ', Q a σ' -> Q' a σ') -> ends p σ Q'.
  Proof.
    intros H HQ. induction H.
    - apply ends_ret. auto.
    - apply ends_vis; auto.
    - apply ends_iter. auto.
    - apply ends_call. auto.
  Qed.

  Lemma pbind_then {A B C} (p : P A) (f : A -> P B) (g : B -> P C) :
    pbind (pbind p f) g = pbind p (fun a => pbind (f a) g).
  Proof.
    induction p; cbn; try reflexivity; f_equal;
      repeat (let x := fresh in extensionality x); auto.
  Qed.

  Lemma ends_bind {A B} (p : P A) (f : A -> P B) σ (Q : B -> state -> Prop) :
    ends p σ (fun a σ' => ends (f a) σ' Q) -> ends (pbind p f) σ Q.
  Proof.
    intros H. remember (fun a σ' => ends (f a) σ' Q) as R eqn:ER. induction H; subst; cbn.
    - assumption.
    - apply ends_vis; auto.
    - apply ends_iter. unfold unfold_iter in *. rewrite pbind_then in IHends.
      specialize (IHends eq_refl). erewrite (f_equal (pbind (body s))); [exact IHends |].
      extensionality r. destruct r; reflexivity.
    - apply ends_call. rewrite pbind_then in IHends. auto.
  Qed.

  (** ** Of a thread's whole program *)

  Lemma reaches_first (c c' c'' : Machine.config code obj) :
    moves interp unnamed c c' -> reaches interp unnamed c' c'' -> reaches interp unnamed c c''.
  Proof.
    intros M R. induction R.
    - eapply reaches_step; [apply reaches_refl | exact M].
    - eapply reaches_step; [apply IHR; exact M | eassumption].
  Qed.

  Lemma reaches_from (c c'' : Machine.config code obj) :
    reaches interp unnamed c c'' -> c = c'' \/ exists c', moves interp unnamed c c' /\ reaches interp unnamed c' c''.
  Proof.
    intros R. induction R.
    - left. reflexivity.
    - right. destruct IHR as [-> | (c1 & M & R1)].
      + exists c''. split; [assumption | apply reaches_refl].
      + exists c1. split; [assumption |]. eapply reaches_step; eassumption.
  Qed.

  (** The one thread's step. *)
  Lemma moves_alone (e : running code obj) σ (c' : Machine.config code obj) :
    moves interp unnamed ([e], σ) c' ->
    exists e' σ' started, step interp unnamed e σ e' σ' started /\ c' = (e' :: started, σ').
  Proof.
    intros M. inversion M as [before e0 after σ0 e' σ' started Hstep Hc Hc']. subst.
    destruct before as [| b before]; cbn in *.
    - injection Hc as -> ->. exists e', σ', started. auto.
    - injection Hc as _ Hc. destruct before; discriminate.
  Qed.

  Lemma not_named X (o : Machine.op code obj X) (k : X -> P res) e' σ σ' started :
    runs_named unnamed t o k e' σ σ' started -> False.
  Proof.
    destruct o; cbn; try contradiction. destruct r; [| contradiction].
    intros (p & Hp & _). discriminate.
  Qed.

  Lemma ended_stays r σ r' σ' :
    reaches interp unnamed ([Ended t r], σ) ([Ended t r'], σ') -> r' = r /\ σ' = σ.
  Proof.
    intros R. apply reaches_from in R as [E | (c & M & _)].
    - injection E as -> ->. auto.
    - apply moves_alone in M as (e' & σ1 & started & Hstep & _). contradiction.
  Qed.

  Lemma ends_all (p : P res) σ (Q : res -> state -> Prop) :
    ends p σ Q -> forall r σ',
    reaches interp unnamed ([Running t p], σ) ([Ended t r], σ') -> exists σq, Q r σq /\ σ' = terminate σq t.
  Proof.
    intros H. induction H; intros r σ1 R; apply reaches_from in R as [E | (cfg & M & R)]; try discriminate;
      apply moves_alone in M as (e' & σ2 & started & Hstep & ->); cbn in Hstep.
    - destruct Hstep as (-> & -> & ->). apply ended_stays in R as [-> ->]. eauto.
    - destruct Hstep as [(x & Hop & -> & ->) | Hn]; [| destruct (not_named _ _ _ _ _ _ _ Hn)].
      rewrite H0 in R. eauto.
    - destruct Hstep as (-> & -> & ->). eauto.
    - destruct Hstep as (-> & -> & ->). eauto.
  Qed.

  Lemma ends_some (p : P res) σ (Q : res -> state -> Prop) :
    ends p σ Q -> exists r σq, Q r σq /\ reaches interp unnamed ([Running t p], σ) ([Ended t r], terminate σq t).
  Proof.
    intros H. induction H.
    - exists a, σ. split; [assumption |]. eapply reaches_first; [| apply reaches_refl].
      apply (move interp unnamed [] (Running t (Ret a)) [] σ (Ended t a) (terminate σ t) []). cbn. auto.
    - destruct H as (x & σ' & Hop). destruct (H2 x σ' Hop) as (r & σq & HQ & R).
      exists r, σq. split; [assumption |]. eapply reaches_first; [| exact R].
      apply (move interp unnamed [] (Running t (Vis o k)) [] σ (Running t (k x)) σ' []). cbn.
      left. exists x. rewrite H0. auto.
    - destruct IHends as (r & σq & HQ & R). exists r, σq. split; [assumption |].
      eapply reaches_first; [| exact R].
      apply (move interp unnamed [] (Running t (Iter body s k)) [] σ (Running t (unfold_iter body s k)) σ []).
      cbn. auto.
    - destruct IHends as (r & σq & HQ & R). exists r, σq. split; [assumption |].
      eapply reaches_first; [| exact R].
      apply (move interp unnamed [] (Running t (Call c arg k)) [] σ (Running t (pbind (interp c arg) k)) σ []).
      cbn. auto.
  Qed.

  (** ** States with room

      A state holds finitely many threads and objects, so there is room in it for a new one. The rules below
      are of programs run from such a state: `total p σ Q` is `ends` from a state with room, to one with
      room. *)

  Definition finite (σ : state) : Prop :=
    exists n, forall r, n <= r -> s_th σ r = None /\ s_obj σ r = None /\ s_ext σ r = None.

  Definition total {A : Type} (p : P A) (σ : state) (Q : A -> state -> Prop) : Prop :=
    finite σ -> ends p σ (fun a σ' => finite σ' /\ Q a σ').

  Lemma total_ret {A} (a : A) σ (Q : A -> state -> Prop) : Q a σ -> total (Ret a) σ Q.
  Proof. intros H F. apply ends_ret. auto. Qed.

  Lemma total_wand {A} (p : P A) σ (Q Q' : A -> state -> Prop) :
    total p σ Q -> (forall a σ', Q a σ' -> Q' a σ') -> total p σ Q'.
  Proof. intros H HQ F. eapply ends_wand; [exact (H F) |]. intros a σ' [F' Ha]. auto. Qed.

  Lemma total_bind {A B} (p : P A) (f : A -> P B) σ (Q : B -> state -> Prop) :
    total p σ (fun a σ' => total (f a) σ' Q) -> total (pbind p f) σ Q.
  Proof.
    intros H F. apply ends_bind. eapply ends_wand; [exact (H F) |]. intros a σ' [F' Ha]. exact (Ha F').
  Qed.

  Lemma total_iter {A S B} (body : S -> P (S + B)) s (k : B -> P A) σ (Q : A -> state -> Prop) :
    total (unfold_iter body s k) σ Q -> total (Iter body s k) σ Q.
  Proof. intros H F. apply ends_iter. exact (H F). Qed.

  Lemma total_call {A} c arg (k : res -> P A) σ (Q : A -> state -> Prop) :
    total (pbind (interp c arg) k) σ Q -> total (Call c arg k) σ Q.
  Proof. intros H F. apply ends_call. exact (H F). Qed.

  (** An operation that starts no thread: it can take a step, and each step it can take keeps the room and
      leads to the end. *)
  Lemma total_vis {A X} (o : Machine.op code obj X) (k : X -> P A) σ (Q : A -> state -> Prop) :
    forked interp σ o = [] ->
    (finite σ -> exists x σ', opstep t o σ x σ') ->
    (forall x σ', finite σ -> opstep t o σ x σ' -> finite σ' /\ total (k x) σ' Q) ->
    total (Vis o k) σ Q.
  Proof.
    intros Hf Hsome Hall F. apply ends_vis; [exact (Hsome F) | exact Hf |].
    intros x σ' Hop. destruct (Hall x σ' F Hop) as [F' H]. exact (H F').
  Qed.

End Total.
