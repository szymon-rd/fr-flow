(** A method of the code computes a function.

    A claim about a class is stated over functions on typed values: what a member gives, and what the object is
    after it, from what the object is and what the member is given. What ties such a function to the code is
    said here, over the machine's runs alone. A call (`calls`): a thread calls the method, alone, from a state
    it can call from (`callable`) in which the object and the arguments are read as typed values
    (`Reading.reading`), and the call returns a result and leaves the object read as typed values. A function
    is computed by the method (`computed`) when, of every object and arguments some call is of, what the
    function gives is what one of those calls gave and left.

    Nothing here says how a claim is proven. A proof may step through the code where it needs a value. It may
    also name a function, prove that every call of the method from a readable state ends with what that
    function gives (`Total.total`), and reason about that function: any function the method computes is then
    that one (`computed_model`). *)

From Stdlib Require Import String List Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Value.
Require Import FrFlow.Code.Reading FrFlow.Rules.Total.
Import ListNotations.

Definition state : Type := Machine.state code obj.
Definition program : Type := Machine.P code obj (Machine.res code obj).

(** ** The arguments of a call, read *)

(** The readings of a method's parameters, in order: the arguments are read as the tuple of what each is. *)
Inductive params : Type -> Type :=
  | p_nil : params unit
  | p_cons {A B : Type} (r : reading A) (rest : params B) : params (A * B).

Fixpoint read_params {X : Type} (ps : params X) (h : heap) (vs : list val) : option X :=
  match ps in params X return option X with
  | p_nil => match vs with [] => Some tt | _ => None end
  | p_cons r rest =>
      match vs with
      | v :: more =>
          match read r h v, read_params rest h more with Some a, Some b => Some (a, b) | _, _ => None end
      | [] => None
      end
  end.

Fixpoint param_touches {X : Type} (ps : params X) : list string :=
  match ps with p_nil => [] | p_cons r rest => touches r ++ param_touches rest end.

Lemma params_kept {X} (ps : params X) h h' vs x :
  read_params ps h vs = Some x -> agree (param_touches ps) h h' -> read_params ps h' vs = Some x.
Proof.
  revert vs. induction ps as [| A B r rest IH]; intros vs H Ha; [exact H |]. cbn in *.
  apply agree_more in Ha as [Ha Hb]. destruct vs as [| v more]; [discriminate |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_params rest h more) as [b |] eqn:Er; [| discriminate].
  rewrite (kept r E Ha), (IH b more Er Hb). exact H.
Qed.

Lemma params_made {X} (ps : params X) x h :
  room h -> exists h' vs, extends h h' /\ room h' /\ read_params ps h' vs = Some x.
Proof.
  revert h. induction ps as [| A B r rest IH]; intros h Hr.
  - destruct x. exists h, []. auto using extends_refl.
  - destruct x as [a b]. destruct (IH b h Hr) as (h1 & vs & He & Hr1 & Hvs).
    destruct (made r h1 a Hr1) as (h2 & v & He2 & Hr2 & Hv). exists h2, (v :: vs).
    repeat split; eauto using extends_trans. cbn.
    rewrite Hv, (params_kept rest _ _ _ _ Hvs (extends_agree _ _ _ He2)). reflexivity.
Qed.

Lemma read_param_inv {A B} (r : reading A) (rest : params B) h vs a b :
  read_params (p_cons r rest) h vs = Some (a, b) ->
  exists v more, vs = v :: more /\ read r h v = Some a /\ read_params rest h more = Some b.
Proof.
  intros H. cbn in H. destruct vs as [| v more]; [discriminate |].
  destruct (read r h v) as [a' |] eqn:Ea; [| discriminate].
  destruct (read_params rest h more) as [b' |] eqn:Eb; [| discriminate].
  injection H as -> ->. exists v, more. auto.
Qed.

Lemma read_params_nil h vs x : read_params p_nil h vs = Some x -> vs = [].
Proof. cbn. destruct vs; [reflexivity | discriminate]. Qed.

(** The arguments read, taken apart: each with what it is read as. *)
Ltac read_args H :=
  repeat lazymatch type of H with
    | read_params (p_cons _ _) _ _ = Some ?a =>
        (tryif is_var a then destruct a as [? a] else idtac);
        let v := fresh "v" in let Hv := fresh "Hv" in
        apply read_param_inv in H as (v & ? & -> & Hv & H)
    end;
  apply read_params_nil in H; subst.

Section Computes.

  (** What each call runs: the machine's. *)
  Variable interp : code -> val -> program.

  (** A method called on an object. *)
  Definition call (s : sym) (on : val) (args : list val) : program :=
    Call (Method s) (VList (on :: args)) (fun r => Ret r).

  (** A call by one thread, alone, that returned: from a state, what it gave and the state it left. *)
  Definition returned (t : tid) (s : sym) (on : val) (args : list val) (σ : state) (v : val) (σ' : state) : Prop :=
    Machine.reaches interp unnamed ([Running t (call s on args)], σ) ([Ended t (inr v)], σ').

  (** A state a thread can call from: it holds finitely many threads and objects, nothing has gone wrong in it,
      and the caller is a thread that has been started. *)
  Definition callable (t : tid) (σ : state) : Prop :=
    finite σ /\ s_wrong σ = None /\ exists c i, s_th σ t = Some (Thread c TStarted i).

  Context {S A R : Type}.
  Variable holds : reading S.     (* the object, read *)
  Variable given : params A.      (* the arguments, read *)
  Variable gives : reading R.     (* the result, read *)
  Variable s : sym.

  (** A state a thread calls the method from, on an object and arguments read as `st` and `a`. *)
  Definition called (t : tid) (σ : state) (on : val) (args : list val) (st : S) (a : A) : Prop :=
    callable t σ /\ read holds (s_obj σ) on = Some st /\ read_params given (s_obj σ) args = Some a.

  (** What a call gave and left, read as `r` and `st'`. *)
  Definition gave (σ' : state) (on v : val) (r : R) (st' : S) : Prop :=
    read gives (s_obj σ') v = Some r /\ read holds (s_obj σ') on = Some st'.

  Definition calls (st : S) (a : A) (r : R) (st' : S) : Prop :=
    exists t σ on args v σ', called t σ on args st a /\ returned t s on args σ v σ' /\ gave σ' on v r st'.

  Definition computed (m : S -> A -> R * S) : Prop :=
    forall st a r st', calls st a r st' -> calls st a (fst (m st a)) (snd (m st a)).

  (** A function that gives what one the method computes gives is computed by it. *)
  Lemma computed_ext (m m' : S -> A -> R * S) : (forall st a, m st a = m' st a) -> computed m -> computed m'.
  Proof. intros E H st a r st' Hc. rewrite <- E. exact (H st a r st' Hc). Qed.

  (** ** A function named, and proven to be what the method computes *)

  (** Every call of the method from a readable state ends, with what `model` gives. *)
  Definition models (model : S -> A -> R * S) : Prop :=
    forall t σ on args st a, called t σ on args st a ->
      total interp t (interp (Method s) (VList (on :: args))) σ
        (fun r σ' => exists v, r = inr v /\ gave σ' on v (fst (model st a)) (snd (model st a))).

  Lemma terminate_objects (σ : state) t : s_obj (terminate σ t) = s_obj σ.
  Proof. unfold terminate. destruct (s_th σ t); reflexivity. Qed.

  Lemma models_ends model t σ on args st a :
    models model -> called t σ on args st a ->
    ends interp t (call s on args) σ
      (fun r σ' => exists v, r = inr v /\ gave σ' on v (fst (model st a)) (snd (model st a))).
  Proof.
    intros Hm Hc. apply ends_call. apply ends_bind.
    eapply ends_wand; [exact (Hm _ _ _ _ _ _ Hc (proj1 (proj1 Hc))) |].
    intros r σ' [_ H]. apply ends_ret. exact H.
  Qed.

  (** Every typed object and arguments are those of some state a thread can call from. *)
  Lemma some_called (st : S) (a : A) : exists t σ on args, called t σ on args st a.
  Proof.
    assert (room (fun _ => None)) as Hr by (exists 0; reflexivity).
    destruct (made holds _ st Hr) as (h1 & on & _ & Hr1 & Hon).
    destruct (params_made given a h1 Hr1) as (h2 & args & He & [n Hn] & Hargs).
    exists 0, (State (fun u => if Nat.eqb u 0 then Some (Thread (Method s) TStarted false) else None) h2
      (fun _ => None) None), on, args.
    repeat split; cbn; eauto using kept_extends.
    exists (Datatypes.S n). intros r Hle. cbn. destruct r; [lia |]. repeat split. apply Hn. lia.
  Qed.

  (** The function named is one the method computes. *)
  Lemma models_computed (model : S -> A -> R * S) : models model -> computed model.
  Proof.
    intros Hm st a r st' (t & σ & on & args & v & σ' & Hcalled & Hrun & _).
    destruct (ends_all _ _ _ _ _ (models_ends _ _ _ _ _ _ _ Hm Hcalled) _ _ Hrun) as (σq & (v' & Ev & Hr & Hs) & ->).
    injection Ev as <-. exists t, σ, on, args, v, (terminate σq t). split; [exact Hcalled |]. split; [exact Hrun |].
    unfold gave. rewrite terminate_objects. split; assumption.
  Qed.

  (** A function the method computes is the one named. *)
  Theorem computed_model (model m : S -> A -> R * S) :
    models model -> computed m -> forall st a, m st a = model st a.
  Proof.
    intros Hm Hc st a. destruct (some_called st a) as (t & σ & on & args & Hcalled).
    destruct (ends_some _ _ _ _ _ (models_ends _ _ _ _ _ _ _ Hm Hcalled)) as (r & σq & (v & -> & Hr & Hs) & Hrun).
    assert (calls st a (fst (model st a)) (snd (model st a))) as Hone.
    { exists t, σ, on, args, v, (terminate σq t). unfold gave. rewrite terminate_objects. auto. }
    destruct (Hc _ _ _ _ Hone) as (t' & σ1 & on1 & args1 & v1 & σ1' & Hcalled1 & Hrun1 & Hr1 & Hs1).
    destruct (ends_all _ _ _ _ _ (models_ends _ _ _ _ _ _ _ Hm Hcalled1) _ _ Hrun1)
      as (σq1 & (v' & Ev & Hr' & Hs') & ->).
    injection Ev as <-. rewrite terminate_objects in Hr1, Hs1.
    rewrite Hr1 in Hr'. rewrite Hs1 in Hs'. injection Hr' as Er. injection Hs' as Es.
    destruct (m st a), (model st a). cbn in Er, Es. congruence.
  Qed.

End Computes.
