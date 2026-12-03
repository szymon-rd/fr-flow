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

From Stdlib Require Import String List ZArith Lia Bool Classical ClassicalDescription PropExtensionality.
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

(** ** A value of one of two kinds: an enum's value, an object of one of its cases' classes *)

(** No value is read both ways. *)
Definition disjoint {A B : Type} (ra : reading A) (rb : reading B) : Prop :=
  forall h v a b, read ra h v = Some a -> read rb h v = Some b -> False.

Section Either.
  Context {A B : Type} (ra : reading A) (rb : reading B) (apart : disjoint ra rb).

  Definition read_either (h : heap) (v : val) : option (A + B) :=
    match read ra h v with Some a => Some (inl a) | None => option_map inr (read rb h v) end.

  Lemma either_kept h h' v x :
    read_either h v = Some x -> agree (touches ra ++ touches rb) h h' -> read_either h' v = Some x.
  Proof.
    unfold read_either. intros H Ha. apply agree_more in Ha as [Ha Hb].
    destruct (read ra h v) as [a |] eqn:Ea; [rewrite (kept ra Ea Ha); exact H |].
    destruct (read rb h v) as [b |] eqn:Eb; [| discriminate]. pose proof (kept rb Eb Hb) as Eb'.
    destruct (read ra h' v) as [a' |] eqn:Ea'; [destruct (apart _ _ _ _ Ea' Eb') |]. rewrite Eb'. exact H.
  Qed.

  Lemma either_made h x : room h -> exists h' v, extends h h' /\ room h' /\ read_either h' v = Some x.
  Proof.
    intros Hr. unfold read_either. destruct x as [a | b].
    - destruct (made ra h a Hr) as (h' & v & He & Hr' & Hv). exists h', v. rewrite Hv. auto.
    - destruct (made rb h b Hr) as (h' & v & He & Hr' & Hv). exists h', v. repeat split; auto.
      destruct (read ra h' v) as [a |] eqn:Ea; [destruct (apart _ _ _ _ Ea Hv) |]. rewrite Hv. reflexivity.
  Qed.

  Definition r_either : reading (A + B) :=
    Reading _ read_either (touches ra ++ touches rb) either_kept either_made.

  Lemma read_either_inv h v x :
    read r_either h v = Some x ->
    match x with inl a => read ra h v = Some a | inr b => read rb h v = Some b end.
  Proof.
    cbn. unfold read_either. destruct (read ra h v) as [a |]; [intros [= <-]; reflexivity |].
    destruct (read rb h v) as [b |]; [intros [= <-]; reflexivity | discriminate].
  Qed.

  Lemma read_inl h v a : read ra h v = Some a -> read r_either h v = Some (inl a).
  Proof. intros H. cbn. unfold read_either. rewrite H. reflexivity. Qed.

  Lemma read_inr h v b : read rb h v = Some b -> read r_either h v = Some (inr b).
  Proof.
    intros H. cbn. unfold read_either. destruct (read ra h v) as [a |] eqn:Ea; [destruct (apart _ _ _ _ Ea H) |].
    rewrite H. reflexivity.
  Qed.
End Either.

(** Objects of two classes are read apart. *)
Lemma objects_disjoint {X Y} c (fs : fields X) ok c' (fs' : fields Y) ok' :
  String.eqb c c' = false -> disjoint (r_object c fs ok) (r_object c' fs' ok').
Proof.
  intros Hne h v a b Ha Hb. cbn in Ha, Hb. unfold read_object in Ha, Hb.
  destruct v as [| | | | o | |]; try discriminate. destruct o; try discriminate.
  destruct (h _) as [[k vs] |]; [| discriminate].
  destruct (String.eqb _ c && String.eqb k c) eqn:E; [| discriminate].
  destruct (String.eqb _ c' && String.eqb k c') eqn:E'; [| discriminate].
  apply andb_prop in E as [_ E]. apply andb_prop in E' as [_ E']. apply String.eqb_eq in E, E'. subst.
  rewrite String.eqb_refl in Hne. discriminate.
Qed.

(** What is read apart from each of two readings is read apart from either. *)
Lemma either_disjoint {A B C} (ra : reading A) (rb : reading B) (rc : reading C) apart :
  disjoint ra rb -> disjoint ra rc -> disjoint ra (r_either rb rc apart).
Proof.
  intros Hb Hc h v a x Ha Hx. apply read_either_inv in Hx. destruct x; [exact (Hb _ _ _ _ Ha Hx) |].
  exact (Hc _ _ _ _ Ha Hx).
Qed.

(** ** What a reading that gave a value says of the value read *)

Lemma plain_field (fs : list (string * val)) name v : plain fs name = Some v -> writer fs name = None /\ field fs name = Some v.
Proof. unfold plain. destruct (writer fs name); [discriminate | auto]. Qed.

Lemma read_Z_inv h v z : read r_Z h v = Some z -> v = vbig z.
Proof. cbn. intros H. read_cases H. injection H as <-. reflexivity. Qed.

Lemma read_string_inv h v s : read r_string h v = Some s -> v = vstr s.
Proof. cbn. intros H. read_cases H. injection H as <-. reflexivity. Qed.

Lemma read_unit_inv h v x : read r_unit h v = Some x -> v = VUnit.
Proof. cbn. intros H. read_cases H. reflexivity. Qed.

Lemma read_prop_inv h v (P : Prop) : read r_prop h v = Some P -> exists b, v = VBool b /\ P = (b = true).
Proof. cbn. unfold read_prop. intros H. read_cases H. injection H as <-. eauto. Qed.

(** A truth value read as a proposition it is true exactly when. *)
Lemma read_prop_of h b (P : Prop) : (b = true <-> P) -> read r_prop h (VBool b) = Some P.
Proof. intros H. cbn. f_equal. apply propositional_extensionality. exact H. Qed.

(** The values read as numbers, texts and truth values, each named as the value it is. *)
Ltac read_plain :=
  repeat match goal with
    | H : read r_string _ ?v = Some _ |- _ => is_var v; apply read_string_inv in H; subst v
    | H : read r_Z _ ?v = Some _ |- _ => is_var v; apply read_Z_inv in H; subst v
    | H : read r_unit _ ?v = Some _ |- _ => is_var v; apply read_unit_inv in H; subst v
    | H : read r_prop _ ?v = Some ?P |- _ => is_var v; is_var P; apply read_prop_inv in H as (? & -> & ->)
    end.

(** A proposition tested, as a truth value: true exactly when it holds. *)
Lemma test_true (P : Prop) : (if excluded_middle_informative P then true else false) = true <-> P.
Proof. destruct (excluded_middle_informative P); split; auto; discriminate. Qed.

Lemma test_false (P : Prop) : (if excluded_middle_informative P then true else false) = false <-> ~ P.
Proof. destruct (excluded_middle_informative P); split; auto; try discriminate. intros H. contradiction. Qed.

(** A truth value that is true exactly when a proposition holds is the proposition tested. *)
Lemma test_of (b : bool) (P : Prop) : (b = true <-> P) -> (if excluded_middle_informative P then true else false) = b.
Proof.
  intros H. destruct (excluded_middle_informative P) as [p | n].
  - symmetry. apply H. exact p.
  - destruct b; [destruct n; apply H; reflexivity | reflexivity].
Qed.

Lemma read_iso_inv {A B} (r : reading A) (to : A -> B) from back h v y :
  read (r_iso r to from back) h v = Some y -> exists x, read r h v = Some x /\ y = to x.
Proof. cbn. unfold read_iso. destruct (read r h v) as [x |]; [| discriminate]. intros H. injection H as <-. eauto. Qed.

Lemma read_iso_of {A B} (r : reading A) (to : A -> B) from back h v x :
  read r h v = Some x -> read (r_iso r to from back) h v = Some (to x).
Proof. cbn. unfold read_iso. intros ->. reflexivity. Qed.

Lemma read_list_inv {A} (r : reading A) h v xs :
  read (r_list r) h v = Some xs -> exists vs, v = VList vs /\ read_all r h vs = Some xs.
Proof. cbn. unfold read_list. destruct v; try discriminate. eauto. Qed.

Lemma read_option_inv {A} (r : reading A) h v o :
  read (r_option r) h v = Some o ->
  match o with
  | Some a => exists x, v = some x /\ read r h x = Some a
  | None => v = none
  end.
Proof.
  cbn. unfold read_option. intros H. read_cases H;
    repeat match goal with E : String.eqb _ _ = true |- _ => apply String.eqb_eq in E; subst end;
    injection H as <-; first [reflexivity | eexists; split; [reflexivity | eassumption]].
Qed.

Lemma read_some {A} (r : reading A) h x a : read r h x = Some a -> read (r_option r) h (some x) = Some (Some a).
Proof. cbn. intros ->. reflexivity. Qed.

Lemma read_none {A} (r : reading A) h : read (r_option r) h none = Some None.
Proof. reflexivity. Qed.

Lemma read_object_inv {X} cls (fs : fields X) ok h v x :
  read (r_object cls fs ok) h v = Some x ->
  exists r vs, v = VObj (Ref cls r) /\ h r = Some (cls, vs) /\ read_fields fs h vs = Some x.
Proof.
  cbn. unfold read_object. intros H. read_cases H.
  match goal with Ec : (_ && _) = true |- _ =>
    apply andb_prop in Ec as [E1 E2]; apply String.eqb_eq in E1, E2; subst end.
  eauto.
Qed.

Lemma read_object_of {X} cls (fs : fields X) ok h r vs x :
  h r = Some (cls, vs) -> read_fields fs h vs = Some x -> read (r_object cls fs ok) h (VObj (Ref cls r)) = Some x.
Proof. cbn. intros -> H. rewrite String.eqb_refl. exact H. Qed.

Lemma read_field_inv {A B} name (r : reading A) (rest : fields B) h vs a b :
  read_fields (f_cons name r rest) h vs = Some (a, b) ->
  exists v, plain vs name = Some v /\ read r h v = Some a /\ read_fields rest h vs = Some b.
Proof.
  cbn. destruct (plain vs name) as [v |]; [| discriminate].
  destruct (read r h v) as [a' |] eqn:Ea; [| discriminate].
  destruct (read_fields rest h vs) as [b' |]; [| discriminate].
  intros H. injection H as <- <-. exists v. repeat split. exact Ea.
Qed.

Lemma read_field_of {A B} name (r : reading A) (rest : fields B) h vs v a b :
  plain vs name = Some v -> read r h v = Some a -> read_fields rest h vs = Some b ->
  read_fields (f_cons name r rest) h vs = Some (a, b).
Proof. cbn. intros -> -> ->. reflexivity. Qed.

(** ** Lists read *)

Lemma read_list_of {A} (r : reading A) h vs xs : read_all r h vs = Some xs -> read (r_list r) h (VList vs) = Some xs.
Proof. intros H. exact H. Qed.

Lemma read_all_in {A} (r : reading A) h vs xs v :
  read_all r h vs = Some xs -> In v vs -> exists x, read r h v = Some x /\ In x xs.
Proof.
  revert xs. induction vs as [| w vs IH]; intros xs H Hin; [destruct Hin |]. cbn in H.
  destruct (read r h w) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [ys |] eqn:Er; [| discriminate]. injection H as <-.
  destruct Hin as [<- | Hin]; [exists a; cbn; auto |]. destruct (IH ys eq_refl Hin) as (x & Hx & Hi).
  exists x. cbn. auto.
Qed.

Lemma read_all_app {A} (r : reading A) h vs ws xs ys :
  read_all r h vs = Some xs -> read_all r h ws = Some ys -> read_all r h (vs ++ ws)%list = Some (xs ++ ys)%list.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hw; cbn in *; [injection H as <-; exact Hw |].
  destruct (read r h v) as [a |]; [| discriminate]. destruct (read_all r h vs) as [zs |]; [| discriminate].
  injection H as <-. rewrite (IH zs eq_refl Hw). reflexivity.
Qed.

Lemma read_all_cons {A} (r : reading A) h v vs x xs :
  read r h v = Some x -> read_all r h vs = Some xs -> read_all r h (v :: vs) = Some (x :: xs).
Proof. cbn. intros -> ->. reflexivity. Qed.

(** What a function on values gives of each value is read as what a function on typed values gives of it. *)
Lemma read_all_map {A B} (r : reading A) (r' : reading B) h vs xs (g : val -> val) (k : A -> B) :
  read_all r h vs = Some xs -> (forall v x, In v vs -> read r h v = Some x -> read r' h (g v) = Some (k x)) ->
  read_all r' h (map g vs) = Some (map k xs).
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hg; cbn in *; [injection H as <-; reflexivity |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |]; [| discriminate]. injection H as <-.
  rewrite (Hg v a (or_introl eq_refl) E), (IH zs eq_refl (fun w x Hin => Hg w x (or_intror Hin))). reflexivity.
Qed.

(** A test on values that agrees with a test on what they are read as. *)
Definition tests {A} (r : reading A) h (vs : list val) (f : val -> bool) (p : A -> bool) : Prop :=
  forall v x, In v vs -> read r h v = Some x -> f v = p x.

Lemma tests_tail {A} (r : reading A) h v vs f p : tests r h (v :: vs) f p -> tests r h vs f p.
Proof. intros H w x Hin. apply H. right. exact Hin. Qed.

Lemma read_all_filter {A} (r : reading A) h vs xs f p :
  read_all r h vs = Some xs -> tests r h vs f p -> read_all r h (filter f vs) = Some (filter p xs).
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hf; cbn in *; [injection H as <-; reflexivity |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |] eqn:Ez; [| discriminate]. injection H as <-.
  cbn. rewrite (Hf v a (or_introl eq_refl) E). specialize (IH zs eq_refl (tests_tail _ _ _ _ _ _ Hf)).
  destruct (p a); [cbn; rewrite E, IH; reflexivity | exact IH].
Qed.

Lemma read_all_find {A} (r : reading A) h vs xs f p :
  read_all r h vs = Some xs -> tests r h vs f p ->
  match find f vs with
  | Some v => exists x, read r h v = Some x /\ find p xs = Some x
  | None => find p xs = None
  end.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hf; cbn in *; [injection H as <-; reflexivity |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |] eqn:Ez; [| discriminate]. injection H as <-.
  cbn. rewrite (Hf v a (or_introl eq_refl) E). destruct (p a); [eauto |].
  exact (IH zs eq_refl (tests_tail _ _ _ _ _ _ Hf)).
Qed.

Lemma read_all_existsb {A} (r : reading A) h vs xs f p :
  read_all r h vs = Some xs -> tests r h vs f p -> existsb f vs = existsb p xs.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hf; cbn in *; [injection H as <-; reflexivity |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |] eqn:Ez; [| discriminate]. injection H as <-.
  cbn. rewrite (Hf v a (or_introl eq_refl) E), (IH zs eq_refl (tests_tail _ _ _ _ _ _ Hf)). reflexivity.
Qed.

Lemma read_all_fold {A B} (r : reading A) (rb : reading B) h vs xs (f : val -> val -> val) (k : B -> A -> B) :
  read_all r h vs = Some xs ->
  (forall acc b v x, read rb h acc = Some b -> In v vs -> read r h v = Some x -> read rb h (f acc v) = Some (k b x)) ->
  forall z b, read rb h z = Some b -> read rb h (fold_left f vs z) = Some (fold_left k xs b).
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hf z b Hz; cbn in *; [injection H as <-; exact Hz |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |] eqn:Ez; [| discriminate]. injection H as <-. cbn.
  apply (IH zs eq_refl); [intros acc b' w x Hacc Hin; apply Hf; auto |].
  apply Hf; auto.
Qed.

(** ** Functions on values, from functions on what they are read as *)

(** The test on values that a test on what they are read as is. *)
Definition tested_as {A} (r : reading A) (h : heap) (p : A -> bool) (v : val) : bool :=
  match read r h v with Some x => p x | None => false end.

Lemma tested_as_tests {A} (r : reading A) h vs p : tests r h vs (tested_as r h p) p.
Proof. intros v x _ Hv. unfold tested_as. rewrite Hv. reflexivity. Qed.

(** What a field of an object holds. *)
Definition held_in (h : heap) (name : string) (v : val) : val :=
  match v with
  | VObj (Ref _ r) =>
      match h r with
      | Some (_, fs) => match plain fs name with Some w => w | None => VUnit end
      | None => VUnit
      end
  | _ => VUnit
  end.

Lemma held_in_plain h name c r fs w : h r = Some (c, fs) -> plain fs name = Some w -> held_in h name (VObj (Ref c r)) = w.
Proof. intros Hr Hp. cbn. rewrite Hr, Hp. reflexivity. Qed.

(** ** A heap changed at one object *)

(** `h'` is `h` but at `r`, where it has `o`. *)
Definition put (h : heap) (r : nat) (o : string * list (string * val)) (h' : heap) : Prop :=
  h' r = Some o /\ forall r', r' <> r -> h' r' = h r'.

Lemma put_again h r o1 o2 h1 h2 : put h r o1 h1 -> put h1 r o2 h2 -> put h r o2 h2.
Proof. intros [_ H1] [E H2]. split; [exact E |]. intros r' Hne. rewrite (H2 r' Hne). auto. Qed.

(** A reading that does not look at the changed object's class reads the same after. *)
Lemma put_agree cs h h' r c fs o :
  h r = Some (c, fs) -> existsb (String.eqb c) cs = false -> put h r o h' -> agree cs h h'.
Proof.
  intros Hr Hc [_ H] r' c' fs' Hr' Hin. destruct (Nat.eq_dec r' r) as [-> | Hne]; [| rewrite (H r' Hne); exact Hr'].
  rewrite Hr in Hr'. injection Hr' as <- <-. apply not_true_iff_false in Hc. destruct Hc.
  apply existsb_exists. exists c. split; [exact Hin | apply String.eqb_refl].
Qed.

(** An object made: every object there was is as it was. *)
Lemma put_extends h h' r o : h r = None -> put h r o h' -> extends h h'.
Proof.
  intros Hr [_ H] r' o' Hr'. destruct (Nat.eq_dec r' r) as [-> | Hne]; [congruence | rewrite (H r' Hne); exact Hr'].
Qed.

Lemma read_put {X} (rd : reading X) h h' r c fs o v x :
  h r = Some (c, fs) -> put h r o h' -> existsb (String.eqb c) (touches rd) = false ->
  read rd h v = Some x -> read rd h' v = Some x.
Proof. intros Hr Hp Hc H. exact (kept rd H (put_agree _ _ _ _ _ _ _ Hr Hc Hp)). Qed.

Lemma read_made {X} (rd : reading X) h h' r o v x :
  h r = None -> put h r o h' -> read rd h v = Some x -> read rd h' v = Some x.
Proof. intros Hr Hp H. exact (kept_extends rd _ _ _ _ H (put_extends _ _ _ _ Hr Hp)). Qed.

(** ** A field written *)

(** Two field names that have nothing to do with each other: neither is the other, nor the other's mark. *)
Definition apart (m n : string) : bool :=
  negb (String.eqb m n) && negb (String.eqb m (writing n)) && negb (String.eqb n (writing m)).

Lemma length_append (a b : string) : String.length (a ++ b) = String.length a + String.length b.
Proof. induction a as [| c a IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma writing_ne (n : string) : writing n <> n.
Proof. intros H. apply (f_equal String.length) in H. unfold writing in H. rewrite length_append in H. cbn in H. lia. Qed.

Lemma writing_inj (m n : string) : writing m = writing n -> m = n.
Proof.
  unfold writing. revert n. induction m as [| c m IH]; intros [| d n] H; cbn in H; [reflexivity | | |].
  - apply (f_equal String.length) in H. cbn in H. rewrite length_append in H. cbn in H. lia.
  - apply (f_equal String.length) in H. cbn in H. rewrite length_append in H. cbn in H. lia.
  - injection H as -> H. f_equal. exact (IH n H).
Qed.

Lemma field_without_same (fs : list (string * val)) (n : string) : field (without_field fs n) n = None.
Proof.
  induction fs as [| [k v] rest IH]; cbn; [reflexivity |].
  destruct (String.eqb k n) eqn:E; [exact IH | cbn; rewrite E; exact IH].
Qed.

(** A field once a thread has marked it and stored a value in it (`Meaning.set_field`): it holds the value, no
    thread writes it, and the fields apart from it are as they were. *)
Lemma plain_written_same (fs : list (string * val)) name (w x : val) :
  plain (written (with_field fs (writing name) w) name x) name = Some x.
Proof.
  unfold plain, writer, written. rewrite field_without_same.
  rewrite field_without_other by apply writing_ne. apply field_with_same.
Qed.

Lemma plain_written_other (fs : list (string * val)) name (w x : val) m :
  apart m name = true -> plain (written (with_field fs (writing name) w) name x) m = plain fs m.
Proof.
  unfold apart. intros H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply negb_true_iff, String.eqb_neq in H1, H2, H3.
  assert (writing name <> writing m) as Hw by (intros E; apply writing_inj in E; congruence).
  unfold plain, writer, written.
  rewrite !field_without_other by congruence. rewrite !field_with_other by congruence. reflexivity.
Qed.

(** ** A record's reading taken apart *)

Lemma read_iso_from {A B} (r : reading A) (to : A -> B) from back h v y :
  read r h v = Some (from y) -> read (r_iso r to from back) h v = Some y.
Proof. intros H. rewrite (read_iso_of r to from back h v _ H). f_equal. apply back. Qed.

Lemma read_record_ref {X Y} cls (fs : fields X) ok (to : X -> Y) from back h v y :
  read (r_iso (r_object cls fs ok) to from back) h v = Some y -> exists r, v = VObj (Ref cls r).
Proof.
  intros H. apply read_iso_inv in H as (x & H & _). apply read_object_inv in H as (r & vs & -> & _). eauto.
Qed.

(** A value read as a record is an object of the record's class: the value is named as that object. What is
    known of it stays. *)
Ltac read_ref H :=
  lazymatch type of H with
  | read ?r _ _ = Some _ =>
      let H' := fresh in let p := fresh "r" in
      pose proof H as H'; unfold r in H'; apply read_record_ref in H' as [p ->]
  end.

Ltac read_fields_open H :=
  lazymatch type of H with
  | read_fields (f_cons _ _ _) _ _ = Some ?x =>
      tryif is_var x then destruct x as [? ?] else idtac;
      let v := fresh "v" in let Hp := fresh "Hp" in let Hv := fresh "Hv" in
      apply read_field_inv in H as (v & Hp & Hv & H); read_fields_open H
  | read_fields f_nil _ _ = Some ?x => tryif is_var x then destruct x else idtac; clear H
  | _ => clear H
  end.

(** A value read as a record (`r_iso` of `r_object`, as a model's readings are): the object it is, in the heap,
    and each of its fields with what it is read as. The record is the one made of those. The value may be
    named as an object already (`read_ref`). *)
Ltac read_open H :=
  lazymatch type of H with
  | read ?r _ _ = Some ?y =>
      unfold r in H;
      let x := fresh "x" in let E := fresh "E" in
      apply read_iso_inv in H as (x & H & E);
      let p := fresh "r" in let vs := fresh "vs" in let Hr := fresh "Hr" in let Ev := fresh "E" in
      apply read_object_inv in H as (p & vs & Ev & Hr & H);
      lazymatch type of Ev with ?v = _ => tryif is_var v then subst v else (injection Ev as ->) end;
      read_fields_open H; cbn beta iota in E; try subst y
  end.

(** A record read of an object, or a case of an enum read of an object of the case's class: of each field, in
    order, what its value is read as. The object and its fields as they are (`plain`) are taken from what is
    known. *)
Ltac read_close :=
  lazymatch goal with
  | |- read ?r _ _ = Some _ =>
      unfold r; apply read_iso_from; lazy beta;
      try (lazy beta iota; progress repeat first [apply read_inl | apply read_inr]);
      eapply read_object_of; [eassumption |];
      repeat (eapply read_field_of; [eassumption | |]); try reflexivity
  end.
