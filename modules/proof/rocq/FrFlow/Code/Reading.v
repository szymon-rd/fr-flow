(** A value of the machine read as a typed value.

    A claim about a class is stated over typed values: a number, a text, a truth value, a list, a record. What
    the code runs on is the machine's: values, and a heap of objects. A reading (`reading X`) says which typed
    value a value of the machine is, in a heap, where it is one: a case class's object is read as the record of
    its fields, each read in turn.

    Of every reading two things hold. A value read in a heap is read the same in any heap that has the objects
    of the classes the reading looks at (`touches`) as they were (`kept`): so what is read stays as objects are
    made, and as objects of other classes change. Every typed value is read from some value, in some heap that
    has what a given heap with room has (`made`).

    The readings here are of the types a model's values have; the reading of each type of a model is generated
    from them, where the model is. *)

From Stdlib Require Import String List ZArith Lia Bool Classical PropExtensionality.
Require Import FrFlow.Jvm.Machine FrFlow.Scala.Value FrFlow.Scala.Library.
Import ListNotations.
Open Scope string_scope.
Open Scope bool_scope.

Definition heap : Type := nat -> option (string * list (string * val)).

(** A field as it is while no thread writes it. *)
Definition plain (fs : list (string * val)) (name : string) : option val :=
  match writer fs name with None => field fs name | Some _ => None end.

(** `h'` has the objects of the classes `cs` that `h` has, as they are in `h`. *)
Definition agree (cs : list string) (h h' : heap) : Prop :=
  forall r c fs, h r = Some (c, fs) -> In c cs -> h' r = Some (c, fs).

(** `h'` has every object of `h`, as it is in `h`. *)
Definition extends (h h' : heap) : Prop := forall r o, h r = Some o -> h' r = Some o.

(** A heap of finitely many objects. *)
Definition room (h : heap) : Prop := exists n, forall r, n <= r -> h r = None.

Lemma extends_refl h : extends h h.
Proof. intros r o H. exact H. Qed.

Lemma extends_trans h1 h2 h3 : extends h1 h2 -> extends h2 h3 -> extends h1 h3.
Proof. intros H1 H2 r o H. auto. Qed.

Lemma extends_agree cs h h' : extends h h' -> agree cs h h'.
Proof. intros H r c fs Hr _. auto. Qed.

Lemma agree_more cs cs' h h' : agree (cs ++ cs') h h' -> agree cs h h' /\ agree cs' h h'.
Proof. intros H. split; intros r c fs Hr Hin; apply (H r c fs Hr); apply in_or_app; auto. Qed.

Record reading (X : Type) := Reading {
  read : heap -> val -> option X;
  touches : list string;
  kept : forall h h' v x, read h v = Some x -> agree touches h h' -> read h' v = Some x;
  made : forall h x, room h -> exists h' v, extends h h' /\ room h' /\ read h' v = Some x }.
Arguments read {X} _ _ _.
Arguments touches {X} _.
Arguments kept {X} _ {h h' v x} _ _.
Arguments made {X} _ _ _ _.

Lemma kept_extends {X} (r : reading X) h h' v x : read r h v = Some x -> extends h h' -> read r h' v = Some x.
Proof. intros H E. exact (kept r H (extends_agree _ _ _ E)). Qed.

(** The cases of a reading that gave a value, each taken apart. *)
Ltac read_cases H :=
  unfold option_map in H;
  repeat match type of H with
    | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate H
    end.

(** ** What is no object *)

(** A reading of values that are read with no heap: `of` reads a value, `to` gives the value of each. *)
Definition r_value {X : Type} (get : val -> option X) (to : X -> val) (back : forall x, get (to x) = Some x)
    : reading X :=
  Reading X (fun _ v => get v) [] (fun _ _ _ _ H _ => H)
    (fun h x Hr => ex_intro _ h (ex_intro _ (to x) (conj (extends_refl h) (conj Hr (back x))))).

(** A truth value: a model's is a proposition. *)
Definition read_prop (h : heap) (v : val) : option Prop :=
  match v with VBool b => Some (b = true) | _ => None end.

Lemma prop_made h (P : Prop) : room h -> exists h' v, extends h h' /\ room h' /\ read_prop h' v = Some P.
Proof.
  intros Hr. destruct (classic P) as [HP | HP].
  - exists h, (VBool true). repeat split; auto using extends_refl. cbn. f_equal.
    apply propositional_extensionality. tauto.
  - exists h, (VBool false). repeat split; auto using extends_refl. cbn. f_equal.
    apply propositional_extensionality. split; [discriminate | tauto].
Qed.

Definition r_prop : reading Prop := Reading Prop read_prop [] (fun _ _ _ _ H _ => H) prop_made.

(** A number of any size (`BigInt`). *)
Definition r_Z : reading Z :=
  r_value (fun v => match v with VObj (Big z) => Some z | _ => None end) vbig (fun _ => eq_refl).

Definition r_string : reading string :=
  r_value (fun v => match v with VObj (Str s) => Some s | _ => None end) vstr (fun _ => eq_refl).

Definition r_unit : reading unit :=
  r_value (fun v => match v with VUnit => Some tt | _ => None end) (fun _ => VUnit) (fun x => match x with tt => eq_refl end).

(** ** Data *)

(** A typed value read as another type's: a record as the tuple of its fields. *)
Section Iso.
  Context {A B : Type} (r : reading A) (to : A -> B) (from : B -> A) (back : forall b, to (from b) = b).

  Definition read_iso (h : heap) (v : val) : option B := option_map to (read r h v).

  Lemma iso_kept h h' v x : read_iso h v = Some x -> agree (touches r) h h' -> read_iso h' v = Some x.
  Proof.
    unfold read_iso. intros H Ha. destruct (read r h v) as [a |] eqn:E; [| discriminate].
    rewrite (kept r E Ha). exact H.
  Qed.

  Lemma iso_made h x : room h -> exists h' v, extends h h' /\ room h' /\ read_iso h' v = Some x.
  Proof.
    intros Hr. destruct (made r h (from x) Hr) as (h' & v & He & Hr' & Hv).
    exists h', v. repeat split; auto. unfold read_iso. rewrite Hv. cbn. f_equal. apply back.
  Qed.

  Definition r_iso : reading B := Reading B read_iso (touches r) iso_kept iso_made.
End Iso.

Section Option.
  Context {A : Type} (r : reading A).

  Definition read_option (h : heap) (v : val) : option (option A) :=
    match v with
    | VObj (Data c [x]) => if String.eqb c c_some then option_map Some (read r h x) else None
    | VObj (Data c []) => if String.eqb c c_none then Some None else None
    | _ => None
    end.

  Lemma option_kept h h' v x : read_option h v = Some x -> agree (touches r) h h' -> read_option h' v = Some x.
  Proof.
    unfold read_option. intros H Ha. read_cases H; cbn;
      repeat match goal with E : read r h ?y = Some _ |- _ => rewrite (kept r E Ha); clear E end;
      repeat match goal with E : _ = true |- _ => rewrite E; clear E end; exact H.
  Qed.
  Lemma option_made h x : room h -> exists h' v, extends h h' /\ room h' /\ read_option h' v = Some x.
  Proof.
    destruct x as [a |]; intros Hr.
    - destruct (made r h a Hr) as (h' & v & He & Hr' & Hv). exists h', (some v). repeat split; auto.
      cbn. rewrite Hv. reflexivity.
    - exists h, none. repeat split; auto using extends_refl.
  Qed.

  Definition r_option : reading (option A) := Reading _ read_option (touches r) option_kept option_made.
End Option.

Section Pair.
  Context {A B : Type} (ra : reading A) (rb : reading B).

  Definition read_pair (h : heap) (v : val) : option (A * B) :=
    match v with
    | VObj (Data c [x; y]) =>
        if String.eqb c (tuple 2) then
          match read ra h x, read rb h y with Some a, Some b => Some (a, b) | _, _ => None end
        else None
    | _ => None
    end.

  Lemma pair_kept h h' v x :
    read_pair h v = Some x -> agree (touches ra ++ touches rb) h h' -> read_pair h' v = Some x.
  Proof.
    unfold read_pair. intros H Ha. apply agree_more in Ha as [Ha Hb]. read_cases H.
    repeat match goal with E : String.eqb _ _ = true |- _ => rewrite E; clear E end.
    repeat match goal with
      | E : read ra h ?y = Some _ |- _ => rewrite (kept ra E Ha); clear E
      | E : read rb h ?y = Some _ |- _ => rewrite (kept rb E Hb); clear E
      end.
    exact H.
  Qed.
  Lemma pair_made h x : room h -> exists h' v, extends h h' /\ room h' /\ read_pair h' v = Some x.
  Proof.
    destruct x as [a b]. intros Hr. destruct (made ra h a Hr) as (h1 & v & He & Hr1 & Hv).
    destruct (made rb h1 b Hr1) as (h2 & w & He2 & Hr2 & Hw). exists h2, (pair v w).
    repeat split; eauto using extends_trans. cbn. rewrite (kept_extends ra _ _ _ _ Hv He2), Hw. reflexivity.
  Qed.

  Definition r_pair : reading (A * B) := Reading _ read_pair (touches ra ++ touches rb) pair_kept pair_made.
End Pair.

(** A list: each of its values read. *)
Fixpoint read_all {A : Type} (r : reading A) (h : heap) (vs : list val) : option (list A) :=
  match vs with
  | [] => Some []
  | v :: rest => match read r h v, read_all r h rest with Some a, Some xs => Some (a :: xs) | _, _ => None end
  end.

Lemma read_all_kept {A} (r : reading A) h h' vs xs :
  read_all r h vs = Some xs -> agree (touches r) h h' -> read_all r h' vs = Some xs.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Ha; [exact H |]. cbn in *.
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [ys |]; [| discriminate].
  rewrite (kept r E Ha), (IH ys eq_refl Ha). exact H.
Qed.

Lemma read_all_made {A} (r : reading A) h xs :
  room h -> exists h' vs, extends h h' /\ room h' /\ read_all r h' vs = Some xs.
Proof.
  revert h. induction xs as [| x xs IH]; intros h Hr.
  - exists h, []. auto using extends_refl.
  - destruct (IH h Hr) as (h1 & vs & He & Hr1 & Hvs).
    destruct (made r h1 x Hr1) as (h2 & v & He2 & Hr2 & Hv). exists h2, (v :: vs).
    repeat split; eauto using extends_trans. cbn.
    rewrite Hv, (read_all_kept r _ _ _ _ Hvs (extends_agree _ _ _ He2)). reflexivity.
Qed.

Section List.
  Context {A : Type} (r : reading A).

  Definition read_list (h : heap) (v : val) : option (list A) :=
    match v with VList vs => read_all r h vs | _ => None end.

  Lemma list_kept h h' v x : read_list h v = Some x -> agree (touches r) h h' -> read_list h' v = Some x.
  Proof. intros H Ha. destruct v; try discriminate. exact (read_all_kept r _ _ _ _ H Ha). Qed.

  Lemma list_made h xs : room h -> exists h' v, extends h h' /\ room h' /\ read_list h' v = Some xs.
  Proof.
    intros Hr. destruct (read_all_made r h xs Hr) as (h' & vs & He & Hr' & Hvs). exists h', (VList vs). auto.
  Qed.

  Definition r_list : reading (list A) := Reading _ read_list (touches r) list_kept list_made.
End List.

(** ** Objects *)

(** The fields of an object that are read, each with the reading of what it holds: together they are read as
    the tuple of what each is read as. *)
Inductive fields : Type -> Type :=
  | f_nil : fields unit
  | f_cons {A B : Type} (name : string) (r : reading A) (rest : fields B) : fields (A * B).

Fixpoint read_fields {X : Type} (fs : fields X) (h : heap) (vs : list (string * val)) : option X :=
  match fs in fields X return option X with
  | f_nil => Some tt
  | f_cons name r rest =>
      match plain vs name with
      | Some v => match read r h v, read_fields rest h vs with Some a, Some b => Some (a, b) | _, _ => None end
      | None => None
      end
  end.

Fixpoint field_touches {X : Type} (fs : fields X) : list string :=
  match fs with f_nil => [] | f_cons _ r rest => touches r ++ field_touches rest end.

Fixpoint field_names {X : Type} (fs : fields X) : list string :=
  match fs with f_nil => [] | f_cons name _ rest => name :: field_names rest end.

Lemma fields_kept {X} (fs : fields X) h h' vs x :
  read_fields fs h vs = Some x -> agree (field_touches fs) h h' -> read_fields fs h' vs = Some x.
Proof.
  induction fs as [| A B name r rest IH]; intros H Ha; [exact H |]. cbn in *.
  apply agree_more in Ha as [Ha Hb]. destruct (plain vs name) as [v |]; [| discriminate].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_fields rest h vs) as [b |] eqn:Er; [| discriminate].
  rewrite (kept r E Ha), (IH b eq_refl Hb). exact H.
Qed.

Lemma fields_made {X} (fs : fields X) x h :
  room h -> exists h' vs, extends h h' /\ room h' /\ map fst vs = field_names fs /\
    forall all, (forall n v, In (n, v) vs -> plain all n = Some v) -> read_fields fs h' all = Some x.
Proof.
  revert h. induction fs as [| A B name r rest IH]; intros h Hr.
  - destruct x. exists h, []. repeat split; auto using extends_refl.
  - destruct x as [a b]. destruct (IH b h Hr) as (h1 & vs & He & Hr1 & Hn & Hvs).
    destruct (made r h1 a Hr1) as (h2 & v & He2 & Hr2 & Hv). exists h2, ((name, v) :: vs).
    repeat split; eauto using extends_trans; [cbn; f_equal; exact Hn |].
    intros all Hall. cbn. rewrite (Hall name v (or_introl eq_refl)), Hv.
    rewrite (fields_kept rest _ _ _ _ (Hvs all (fun n w Hin => Hall n w (or_intror Hin)))
      (extends_agree _ _ _ He2)). reflexivity.
Qed.

(** Names that are those of fields: no two the same, and none the mark of another being written. *)
Fixpoint distinct (names : list string) : bool :=
  match names with [] => true | n :: rest => negb (existsb (String.eqb n) rest) && distinct rest end.
Definition clean (names : list string) : bool :=
  distinct names && forallb (fun n => negb (existsb (String.eqb (writing n)) names)) names.

Lemma field_absent (vs : list (string * val)) n : existsb (String.eqb n) (map fst vs) = false -> field vs n = None.
Proof.
  induction vs as [| [m v] vs IH]; [reflexivity |]. cbn. rewrite String.eqb_sym.
  destruct (String.eqb m n); [discriminate | exact IH].
Qed.

Lemma field_present (vs : list (string * val)) n v :
  distinct (map fst vs) = true -> In (n, v) vs -> field vs n = Some v.
Proof.
  induction vs as [| [m w] vs IH]; [intros _ [] |]. cbn. intros Hd [E | Hin].
  - injection E as -> ->. rewrite String.eqb_refl. reflexivity.
  - apply andb_prop in Hd as [Hm Hd]. destruct (String.eqb m n) eqn:E; [| exact (IH Hd Hin)].
    apply String.eqb_eq in E. subst m. apply Bool.negb_true_iff in Hm.
    assert (existsb (String.eqb n) (map fst vs) = true) as Hc; [| congruence].
    apply existsb_exists. exists n. split; [apply in_map_iff; exists (n, v); auto | apply String.eqb_refl].
Qed.

Lemma clean_plain (vs : list (string * val)) n v : clean (map fst vs) = true -> In (n, v) vs -> plain vs n = Some v.
Proof.
  intros Hc Hin. apply andb_prop in Hc as [Hd Hw]. unfold plain, writer.
  rewrite field_absent; [exact (field_present vs n v Hd Hin) |].
  rewrite forallb_forall in Hw. apply Bool.negb_true_iff, Hw, in_map_iff. exists (n, v). auto.
Qed.

Section Object.
  Context {X : Type} (cls : string) (fs : fields X) (ok : clean (field_names fs) = true).

  Definition read_object (h : heap) (v : val) : option X :=
    match v with
    | VObj (Ref c r) =>
        match h r with
        | Some (c', vs) => if String.eqb c cls && String.eqb c' cls then read_fields fs h vs else None
        | None => None
        end
    | _ => None
    end.

  Lemma object_kept h h' v x :
    read_object h v = Some x -> agree (cls :: field_touches fs) h h' -> read_object h' v = Some x.
  Proof.
    unfold read_object. intros H Ha. read_cases H.
    match goal with Ec : (_ && _) = true |- _ =>
      destruct (andb_prop _ _ Ec) as [_ Ecls]; apply String.eqb_eq in Ecls;
      match goal with Eh : h _ = Some _ |- _ => rewrite Ecls in Eh; rewrite (Ha _ _ _ Eh (or_introl eq_refl)) end;
      rewrite <- Ecls at 2; rewrite Ec
    end.
    apply (fields_kept fs _ _ _ _ H). intros r' c' vs' Hr Hin. apply (Ha r' c' vs' Hr). right. exact Hin.
  Qed.

  Lemma object_made h x : room h -> exists h' v, extends h h' /\ room h' /\ read_object h' v = Some x.
  Proof.
    intros Hr. destruct (fields_made fs x h Hr) as (h1 & vs & He & [n Hn] & Hnames & Hvs).
    pose (h2 := fun r => if Nat.eq_dec r n then Some (cls, vs) else h1 r).
    assert (extends h1 h2) as He2.
    { intros r o Ho. unfold h2. destruct (Nat.eq_dec r n) as [-> |]; [| exact Ho].
      rewrite (Hn n (le_n n)) in Ho. discriminate. }
    exists h2, (VObj (Ref cls n)). repeat split; eauto using extends_trans.
    - exists (S n). intros r Hle. unfold h2. destruct (Nat.eq_dec r n); [lia | apply Hn; lia].
    - unfold read_object, h2 at 1. destruct (Nat.eq_dec n n); [| contradiction]. rewrite String.eqb_refl. cbn.
      apply (fields_kept fs h1); [| exact (extends_agree _ _ _ He2)]. apply Hvs. intros m v.
      apply clean_plain. rewrite Hnames. exact ok.
  Qed.

  Definition r_object : reading X := Reading X read_object (cls :: field_touches fs) object_kept object_made.
End Object.
