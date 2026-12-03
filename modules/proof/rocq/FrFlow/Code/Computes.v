(** A method of the code computes a function.

    A claim about a class is stated over functions on typed values: what a member gives, and what the object is
    after it, from what the object is and what the member is given. What ties such a function to the code is
    said here, over the machine's runs alone: `computes`. A method computes a function when every call of it
    that returns, from a state a thread can call from (`callable`) in which the object and the arguments are
    read as typed values, gives a result and leaves the object read as what the function gives of them.

    The typed values are read from the machine's (`holds`, `given`, `gives`): a state and a value, read as a
    typed value, or as none. How each type is read is said where the types are.

    Nothing here says how a claim is proven. A proof may step through the code where it needs a value. It may
    also name a function, prove that the method computes it, and reason about that function: where the method
    returns on every input (`returns`), the function it computes is one (`computed_once`), so what holds of the
    function named holds of any the method computes. *)

From Stdlib Require Import String List.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Value.
Require Import FrFlow.Code.Anf.
Import ListNotations.

Definition state : Type := Machine.state code obj.

Section Computes.

  (** What each call runs, and what a call named by its label alone runs: the machine's. *)
  Variable interp : code -> val -> program.
  Variable named : string -> list val -> option program.

  (** A method called on an object. *)
  Definition call (s : sym) (on : val) (args : list val) : program :=
    Call (Method s) (VList (on :: args)) (fun r => Ret r).

  (** A call by one thread, alone, that returned: from a state, what it gave and the state it left. *)
  Definition returned (t : tid) (s : sym) (on : val) (args : list val) (σ : state) (v : val) (σ' : state) : Prop :=
    Machine.reaches interp named ([Running t (call s on args)], σ) ([Ended t (inr v)], σ').

  (** A state a thread can call from: it holds finitely many threads and objects, nothing has gone wrong in it,
      and the caller is a thread that has been started. *)
  Definition finite (σ : state) : Prop :=
    exists n, forall r, n <= r -> s_th σ r = None /\ s_obj σ r = None /\ s_ext σ r = None.
  Definition callable (t : tid) (σ : state) : Prop :=
    finite σ /\ s_wrong σ = None /\ exists c i, s_th σ t = Some (Thread c TStarted i).

  Variables S A R : Type.
  Variable holds : state -> val -> option S.        (* the object, read *)
  Variable given : state -> list val -> option A.   (* the arguments, read *)
  Variable gives : state -> val -> option R.        (* the result, read *)

  Definition computes (s : sym) (m : S -> A -> R * S) : Prop :=
    forall t σ on args st a v σ',
      callable t σ -> holds σ on = Some st -> given σ args = Some a -> returned t s on args σ v σ' ->
      gives σ' v = Some (fst (m st a)) /\ holds σ' on = Some (snd (m st a)).

  (** The method returns on every input: of every object and arguments, some call returns. *)
  Definition returns (s : sym) : Prop :=
    forall st a, exists t σ on args v σ',
      callable t σ /\ holds σ on = Some st /\ given σ args = Some a /\ returned t s on args σ v σ'.

  (** Where a method returns on every input, it computes one function. *)
  Lemma computed_once (s : sym) (m m' : S -> A -> R * S) :
    returns s -> computes s m -> computes s m' -> forall st a, m st a = m' st a.
  Proof.
    intros Hret Hm Hm' st a.
    destruct (Hret st a) as (t & σ & on & args & v & σ' & Hσ & Hon & Hargs & Hrun).
    destruct (Hm _ _ _ _ _ _ _ _ Hσ Hon Hargs Hrun) as [Hr Hs].
    destruct (Hm' _ _ _ _ _ _ _ _ Hσ Hon Hargs Hrun) as [Hr' Hs'].
    rewrite Hr in Hr'. rewrite Hs in Hs'. injection Hr' as Er. injection Hs' as Es.
    destruct (m st a), (m' st a). cbn in Er, Es. congruence.
  Qed.

End Computes.
