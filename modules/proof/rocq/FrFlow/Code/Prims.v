(** What the operations of the code's statements do (`Anf.prim`, `Anf.exec_prim`).

    Code is normalised into functions of statements (`frflow.core.anf.Normalize`, `Anf.stmt`), which `Anf.step`
    runs. A statement that is an operation, on values, does what is written here: a program of the machine's
    operations, which is what the JVM is taken to do for it. What the code's classes, methods and fields are is
    read of the table. *)

From Stdlib Require Import String List ZArith Bool.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Library FrFlow.Code.Outside.
Import ListNotations.
Open Scope string_scope.
Open Scope bool_scope.
Open Scope meaning_scope.

(** A value given: `oret`, of a value. *)
Abbreviation give v := (@oret val v) (only parsing).

Definition context (T : table) : Meaning.context :=
  Context (equal T) (fun x cls => instance T Library.supers x (TyRef cls)).

(** ** Calls outside the code *)

(** Each argument a definition takes by name is a thunk: `lazy` says which it takes so. *)
Definition thunks (lazy : list bool) (args : list val) : bool :=
  forallb (fun given => match given with
    | (true, VCode (Thunk _ _)) => true
    | (true, _) => false
    | (false, _) => true
    end) (combine lazy args).

(** A definition from outside called. An argument it takes by name is given as a thunk; one given
    evaluated there is stuck. *)
Definition call_extern (T : table) (s : sym) (on : val) (targs : list ty) (args : list val) : D :=
  match s with
  | Member owner name signature =>
      match Outside.outside owner name signature with
      | Some p =>
          if thunks (p_by_name p) args then p_run p (context T) on targs args
          else stuck "an argument taken by name, given evaluated"
      | None =>
          match args with
          | [] =>
              if String.eqb signature "" || String.eqb signature "package"
              then oret (VObj (Module (owner ++ "." ++ name)))
              else stuck ("a definition from outside with no meaning here: " ++ owner ++ "." ++ name)
          | _ => stuck ("a definition from outside with no meaning here: " ++ owner ++ "." ++ name)
          end
      end
  | _ => stuck "a definition from outside that is no member"
  end.

(** Where the code is read, a definition from outside is taken to take the arguments `lazy` by name, which
    decides how each argument is written (a thunk, or a value): it is so where the library says the same. *)
Definition takes (s : sym) (lazy : list bool) : bool :=
  match s with
  | Member owner name signature =>
      match Outside.outside owner name signature with
      | Some p => if list_eq_dec Bool.bool_dec (p_by_name p) lazy then true else false
      | None => match lazy with [] => true | _ => false end
      end
  | _ => false
  end.

(** Whether a member called with no argument is a value the object's class holds under the member's name: a
    `val` of a class implements a member without parameters of what the class inherits (SLS 5.1.4). *)
Definition val_member (T : table) (on : val) (s : sym) (args : list val) : bool :=
  match on, s, args with
  | VObj (Ref cls _), Member _ name _, [] =>
      match named T cls name with Some (ValDef _ flags _ _) => negb (flagged "Module" flags) | _ => false end
  | _, _, _ => false
  end.

(** A method declared outside, called on a value: the object's own, where it is an object of the code that has
    it as a method or holds it as a value. *)
Definition call_override (T : table) (s : sym) (on : val) (targs : list ty) (args : list val) : D :=
  match implemented T on s with
  | Some d =>
      if existsb by_name (params d) then stuck "an argument taken by name, given evaluated"
      else call_method s on args
  | None => if val_member T on s args then call_method s on args else call_extern T s on targs args
  end.

(** ** What is said of every value *)

Definition truth (m : X bool) : D := b <~ m ;; oret (VBool b).
Definition eq_ (T : table) (a b : val) : D := truth (equal T a b).
Definition ne_ (T : table) (a b : val) : D := truth (r <~ equal T a b ;; oret (negb r)).
Definition ref_eq (T : table) (a b : val) : D :=
  match a, b with
  | VObj (Ref c r), VObj (Ref c' r') => oret (VBool (same_place r r' && String.eqb c c'))
  | _, _ =>
      match same_val T 1 a b with
      | Some r => oret (VBool r)
      | None => stuck "two objects compared for identity that this meaning cannot tell apart"
      end
  end.
Definition instance_of (T : table) (v : val) (t : ty) : D :=
  match instance T Library.supers v t with
  | Some b => oret (VBool b)
  | None => stuck "a test of a type that is not a class"
  end.
Definition cast (T : table) (v : val) (t : ty) : D :=
  match instance T Library.supers v t with
  | Some false => match v with VObj Null => oret v | _ => othrow (Machine.Other "java.lang.ClassCastException") end
  | _ => oret v
  end.

(** ** Variables, fields, objects *)

Definition get_var (T : table) (v : val) : D := Meaning.held v.
Definition get_field (T : table) (v : val) (name : string) : D := Meaning.get_field v name.
Definition set_field (T : table) (v : val) (name : string) (x : val) : D := Meaning.set_field T v name x.
Definition call_method (T : table) (s : sym) (on : val) (args : list val) : D := Meaning.call_method s on args.
Definition module_obj (T : table) (cls : string) : D := Meaning.module_obj T cls.
Definition captured (T : table) (on : val) : X scope := Meaning.captured on.

Definition new_var (T : table) (cls : string) (v : val) : D :=
  r <~ oop (ObjNew cls [(var_field, v)]) ;; oret (vref cls r).

Definition set_var (T : table) (x v : val) : D :=
  match x with
  | VObj (Ref _ r) => _ <~ oop (ObjMark r var_field) ;; _ <~ oop (ObjSet r var_field v) ;; oret VUnit
  | _ => stuck "an assignment to what is no variable"
  end.

(** A function made in the code, called. *)
Definition apply_ (T : table) (f : val) (args : list val) : D :=
  match f with
  | VCode c => ocall c (VList args)
  | _ => stuck "a call of what is no function"
  end.

(** An object of a class of the code made: one of a class written inside a method keeps
    the variables in scope where it is made. *)
Definition new_ (T : table) (cls : string) (kept : scope) (vs : list val) : D :=
  r <~ oop (ObjNew cls (fields_of T cls ++ if is_local cls then [(scope_field, scope_val kept)] else [])) ;;
  _ <~ ocall (Init cls) (VList (vref cls r :: vs)) ;;
  oret (vref cls r).

Definition init_ (T : table) (cls : string) (this : val) (vs : list val) : D := ocall (Init cls) (VList (this :: vs)).

(** ** What a function captures *)

(** A captured variable. It is asked for where it is in scope (`Anf.bound`). *)
Definition captured_value (sc : scope) (k : string) : val := match lookup sc k with Some v => v | None => VUnit end.

(** ** Control *)

Definition return_from (T : table) (v : val) (from : string) : D := Ret (Brk v from).
Definition rethrow (T : table) (x : exn) : D := othrow x.
Definition match_error (T : table) : D := othrow (Machine.Other "scala.MatchError").

(** ** Patterns *)

(** What an extractor gave, taken apart into the `n` parts its pattern has (`Anf.Unapply`):
    nothing, where it gave that the value is not taken. *)
Definition unapplied (T : table) (n : nat) (r : val) : X (option (list val)) :=
  let sized (xs : list val) : X (option (list val)) :=
    if Nat.eqb (List.length xs) n then oret (Some xs)
    else stuck "a pattern with more or fewer parts than the value" in
  match r with
  | VBool b => oret (if b then Some (repeat VUnit n) else None)
  | VObj (Data c xs) =>
      if String.eqb c "scala.None$" then oret None
      else if String.eqb c "scala.Some" then
        if Nat.eqb n 1
        then match xs with [_] => sized xs | _ => stuck "an extractor's result that does not fit the pattern" end
        else match xs with
             | [VObj (Data _ parts)] => sized parts
             | _ => stuck "an extractor's result that does not fit the pattern"
             end
      else sized xs
  | VObj (Ref _ _) => xs <~ components T r 1 n ;; sized xs
  | VList (x :: xs) => sized [x; VList xs]
  | _ => stuck "an extractor's result that is no option, no truth value and no product"
  end.
