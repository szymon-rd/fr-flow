(** A call among others: its runs.

    A thread runs a program while other threads run theirs. Some of the calls the program makes are its steps
    (`is_step`): calls that change what it shares with the others. `among p σ r σ' es`: a run of `p` from `σ`, by
    the thread's own moves on the machine, in which each step is run apart, to its end, with no other thread
    taking a step during it, and before each step the others have moved the state, to any state. The run gives
    `r`, leaves `σ'`, and `es` tells its steps, in order: for each the state the program had come to, the
    state the others left, and the state the step left.

    It is the reading of a call whose steps are transactions on what it shares: the others act between its
    steps and not during one.

    The rules of `Total`, with the others relied on (`rely`) and the steps guaranteed (`guarantee`), speak of
    these runs (`ends_among`): in a run where each move of the others is one relied on, each step is one
    guaranteed and the end meets the postcondition. A run in which the others leave the state as it is is a
    run of the machine (`among_alone`). *)

From Stdlib Require Import String List FunctionalExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Value.
Require Import FrFlow.Rules.Total.
Import ListNotations.

Section Among.

  Variable interp : code -> val -> Machine.P code obj (Machine.res code obj).
  Variable t : tid.

  (** The calls that are steps. *)
  Variable is_step : code -> bool.

  Abbreviation state := (Machine.state code obj).
  Abbreviation P := (Machine.P code obj).
  Abbreviation res := (Machine.res code obj).

  (** A step of a run: the state the program had come to, the state the others left, and the state the step
      left. *)
  Inductive event : Type := Step (before moved after : state).

  (** Whether the program is at a step. *)
  Definition at_step (p : P res) : bool := match p with Call c _ _ => is_step c | _ => false end.

  Inductive among : P res -> state -> res -> state -> list event -> Prop :=
    | among_end r σ : among (Ret r) σ r σ []
    | among_move p σ p' σ' r σ'' es :
        at_step p = false -> moves interp unnamed ([Running t p], σ) ([Running t p'], σ') ->
        among p' σ' r σ'' es -> among p σ r σ'' es
    | among_step c arg k σ σ1 v σ2 r σ'' es :
        is_step c = true -> returns interp t c arg σ1 v σ2 -> among (k v) σ2 r σ'' es ->
        among (Call c arg k) σ r σ'' (Step σ σ1 σ2 :: es).

  Lemma among_inv p σ r σ'' es :
    among p σ r σ'' es ->
    match p with
    | Ret a => a = r /\ σ'' = σ /\ es = []
    | _ =>
        if at_step p
        then match p with
             | Call c arg k =>
                 exists σ1 v σ2 es', returns interp t c arg σ1 v σ2 /\ among (k v) σ2 r σ'' es' /\
                   es = Step σ σ1 σ2 :: es'
             | _ => False
             end
        else exists p' σ', moves interp unnamed ([Running t p], σ) ([Running t p'], σ') /\ among p' σ' r σ'' es
    end.
  Proof.
    intros H. destruct H as [r σ | p σ p' σ' r σ'' es Hc M H | c arg k σ σ1 v σ2 r σ'' es Hs Hr H].
    - auto.
    - rewrite Hc. destruct p; eauto.
      apply moves_alone in M as (e' & σ2 & started & Hstep & E). cbn in Hstep.
      destruct Hstep as (-> & _ & _). discriminate E.
    - cbn. rewrite Hs. eauto 8.
  Qed.

  (** ** With the others idle, a run of the machine *)

  Lemma reaches_then (a b c : Machine.config code obj) :
    reaches interp unnamed a b -> reaches interp unnamed b c -> reaches interp unnamed a c.
  Proof.
    intros Hab Hbc. induction Hbc as [c | c c1 c2 Hbc IH M]; [exact Hab |].
    eapply reaches_step; [exact (IH Hab) | exact M].
  Qed.

  (** A move to one thread's program is a move of one thread's program. *)
  Lemma moved_alone (c : Machine.config code obj) p' σ' :
    moves interp unnamed c ([Running t p'], σ') ->
    exists p σ, c = ([Running t p], σ) /\ step interp unnamed (Running t p) σ (Running t p') σ' [].
  Proof.
    intros M. inversion M as [before e after σ e1 σ1 started Hstep Hc Hc']. subst.
    destruct before as [| b before]; [| destruct before; discriminate].
    cbn in *. injection Hc' as -> Hrest. destruct after; [| discriminate]. cbn in Hrest. subst started.
    destruct e as [u p | u r]; [| contradiction]. exists p, σ.
    assert (u = t) as ->; [| auto].
    cbn in Hstep. destruct p; cbn in Hstep.
    - destruct Hstep as (E & _). discriminate E.
    - destruct Hstep as [(x & _ & E & _) | Hn]; [injection E; auto |].
      destruct o; cbn in Hn; try contradiction. destruct r; [| contradiction].
      destruct Hn as (q & Hq & _). discriminate Hq.
    - destruct Hstep as (E & _). injection E. auto.
    - destruct Hstep as (E & _). injection E. auto.
  Qed.

  (** What a program does is what it does first in a longer one. *)
  Lemma reaches_bind (p : P res) (k : res -> P res) σ (c : Machine.config code obj) :
    reaches interp unnamed ([Running t p], σ) c -> forall p' σ', c = ([Running t p'], σ') ->
    reaches interp unnamed ([Running t (pbind p k)], σ) ([Running t (pbind p' k)], σ').
  Proof.
    intros Hr. remember ([Running t p], σ) as c0 eqn:E0.
    induction Hr as [c | c c1 c2 Hr IH M]; intros p' σ' E; subst.
    - injection E as <- <-. apply reaches_refl.
    - apply moved_alone in M as (q & σ1 & -> & Hstep). eapply reaches_step; [exact (IH eq_refl _ _ eq_refl) |].
      destruct q; cbn in Hstep.
      + destruct Hstep as (E & _). discriminate E.
      + destruct Hstep as [(x & Hop & E & Hf) | Hn]; [| destruct (not_named _ _ _ _ _ _ _ _ Hn)].
        injection E as ->.
        apply (move interp unnamed [] (Running t (Vis o (fun y => pbind (k0 y) k))) [] σ1
          (Running t (pbind (k0 x) k)) σ' []). cbn. left. exists x. rewrite <- Hf. auto.
      + destruct Hstep as (E & -> & _). injection E as ->.
        replace (pbind (unfold_iter body s k0) k) with (unfold_iter body s (fun b => pbind (k0 b) k)).
        * apply (move interp unnamed [] (Running t (Iter body s (fun b => pbind (k0 b) k))) [] σ1 _ σ1 []).
          cbn. auto.
        * unfold unfold_iter. rewrite pbind_then. f_equal. extensionality x. destruct x; reflexivity.
      + destruct Hstep as (E & -> & _). injection E as ->. rewrite pbind_then.
        apply (move interp unnamed [] (Running t (Call c arg (fun r => pbind (k0 r) k))) [] σ1 _ σ1 []).
        cbn. auto.
  Qed.

  (** A call that returns, in the program that makes it. *)
  Lemma returns_call c arg (k : res -> P res) σ v σ' :
    returns interp t c arg σ v σ' ->
    reaches interp unnamed ([Running t (Call c arg k)], σ) ([Running t (k v)], σ').
  Proof.
    intros Hr. eapply reaches_first; [| exact (reaches_bind _ k _ _ Hr _ _ eq_refl)].
    apply (move interp unnamed [] (Running t (Call c arg k)) [] σ (Running t (pbind (interp c arg) k)) σ []).
    cbn. auto.
  Qed.

  (** The others leave the state as it is. *)
  Definition idle (e : event) : Prop := match e with Step σ σ1 _ => σ1 = σ end.

  Theorem among_alone p σ r σ' es :
    among p σ r σ' es -> Forall idle es ->
    reaches interp unnamed ([Running t p], σ) ([Running t (Ret r)], σ').
  Proof.
    intros H. induction H as [r σ | p σ p' σ' r σ'' es Hc M H IH
      | c arg k σ σ1 v σ2 r σ'' es Hs Hr H IH]; intros Hi.
    - apply reaches_refl.
    - eapply reaches_first; [exact M | exact (IH Hi)].
    - inversion Hi as [| e1 l1 E Hi']; subst. cbn in E. subst σ1.
      eapply reaches_then; [exact (returns_call _ _ _ _ _ _ Hr) | exact (IH Hi')].
  Qed.

  (** ** The rules speak of these runs *)

  Variable R : state -> state -> Prop.
  Variable G : state -> state -> state -> Prop.

  Definition relied (e : event) : Prop := match e with Step σ σ1 _ => R σ σ1 end.
  Definition guaranteed (e : event) : Prop := match e with Step σ σ1 σ2 => G σ σ1 σ2 end.

  (** Before each step the others move as relied on, and the step is as guaranteed. *)
  Definition stepping : interference := {| steps := is_step; rely := R; guarantee := G |}.

  Theorem ends_among (p : P res) σ (Q : res -> state -> Prop) :
    ends interp t (others := stepping) p σ Q ->
    forall r σ' es, among p σ r σ' es -> Forall relied es -> Forall guaranteed es /\ Q r σ'.
  Proof.
    intros H. induction H as [a σ Q HQ | X o k σ Q Hsome Hf Hall IH | S B body s k σ Q H IH
      | c arg k σ Q Hs H IH | c arg k σ Q Hs Hg Hk IH]; intros r σ' es Hrun Hrel; apply among_inv in Hrun;
      cbn [at_step] in Hrun.
    - destruct Hrun as (-> & -> & ->). auto.
    - destruct Hrun as (p' & σ1 & M & Hrun).
      apply moves_alone in M as (e' & σ2 & started & Hstep & E). cbn in Hstep.
      destruct Hstep as [(x & Hop & -> & ->) | Hn]; [| destruct (not_named _ _ _ _ _ _ _ _ Hn)].
      rewrite Hf in E. injection E as -> ->. eauto.
    - destruct Hrun as (p' & σ1 & M & Hrun).
      apply moves_alone in M as (e' & σ2 & started & Hstep & E). cbn in Hstep.
      destruct Hstep as (-> & -> & ->). injection E as -> ->. eauto.
    - cbn in Hs. rewrite Hs in Hrun. destruct Hrun as (p' & σ1 & M & Hrun).
      apply moves_alone in M as (e' & σ2 & started & Hstep & E). cbn in Hstep.
      destruct Hstep as (-> & -> & ->). injection E as -> ->. eauto.
    - cbn in Hs. rewrite Hs in Hrun. destruct Hrun as (σ1 & v & σ2 & es' & Hr & Hrun & ->).
      inversion Hrel as [| e1 l1 Hrely Hrel']; subst.
      destruct (IH σ1 v σ2 Hrely Hr _ _ _ Hrun Hrel') as [Hgs HQ]. split; [| exact HQ].
      constructor; [exact (Hg σ1 v σ2 Hrely Hr) | exact Hgs].
  Qed.

End Among.
