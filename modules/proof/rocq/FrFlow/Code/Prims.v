(** What the operations of the code's statements do (`Ir.prim`, `Ir.does`).

    Code is read into statements (`frflow.core.staged.Stage`, `Ir.stmt`), which `Ir.step` runs. A statement that
    is an operation, on values, does what is written here: a program of the machine's operations, which is what
    the JVM is taken to do for it. What the code's classes, methods and fields are is read of the table. *)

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

(** A definition from outside called on evaluated arguments (`Meaning.call_outside`). One that takes an
    argument unevaluated is not called so: it is stuck. *)
Definition out (T : table) (s : sym) (on : val) (targs : list ty) (args : list val) : D :=
  match s with
  | Member owner name signature =>
      match Outside.outside owner name signature with
      | Some p =>
          if existsb (fun b => b) (firstn (List.length args) (p_lazy p))
          then stuck "an argument taken unevaluated, given evaluated"
          else p_run p (context T) on targs args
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

(** Where the code is read, a definition from outside is taken to take the arguments `lazy` unevaluated, which
    decides how each argument is written (`Ir.OutLazy`): it is so where the library says the same. *)
Definition takes (s : sym) (lazy : list bool) : bool :=
  match s with
  | Member owner name signature =>
      match Outside.outside owner name signature with
      | Some p => if list_eq_dec Bool.bool_dec (p_lazy p) lazy then true else false
      | None => match lazy with [] => true | _ => false end
      end
  | _ => false
  end.

(** A method declared outside, called on a value: the object's own, where it is an object of the code that has
    it (`Meaning.select_with`). *)
Definition own (T : table) (s : sym) (on : val) (targs : list ty) (args : list val) : D :=
  match implemented T on s with
  | Some d =>
      if existsb by_name (params d) then stuck "an argument taken unevaluated, given evaluated"
      else call_method s on args
  | None => out T s on targs args
  end.

(** ** What is said of every value (`Meaning.universal`) *)

Definition truth (m : X bool) : D := b <~ m ;; oret (VBool b).
Definition eq_ (T : table) (a b : val) : D := truth (equal T a b).
Definition ne_ (T : table) (a b : val) : D := truth (r <~ equal T a b ;; oret (negb r)).
Definition same_ (T : table) (a b : val) : D :=
  match same_val T 1 a b with
  | Some r => oret (VBool r)
  | None => stuck "two objects compared for identity that this meaning cannot tell apart"
  end.
Definition is_instance (T : table) (v : val) (t : ty) : D :=
  match instance T Library.supers v t with
  | Some b => oret (VBool b)
  | None => stuck "a test of a type that is not a class"
  end.
Definition as_instance (T : table) (v : val) (t : ty) : D :=
  match instance T Library.supers v t with
  | Some false => match v with VObj Null => oret v | _ => othrow (Machine.Other "java.lang.ClassCastException") end
  | _ => oret v
  end.

(** ** Variables, fields, objects *)

Definition held (T : table) (v : val) : D := Meaning.held v.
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

(** A function made in the code, called (`Meaning.call_local`). *)
Definition apply_ (T : table) (f : val) (args : list val) : D :=
  match f with
  | VCode c => ocall c (VList args)
  | _ => stuck "a call of what is no function"
  end.

(** An object of a class of the code made (`Meaning.construct`): one of a class written inside a method keeps
    the variables in scope where it is made. *)
Definition construct_ (T : table) (cls : string) (kept : scope) (vs : list val) : D :=
  r <~ oop (ObjNew cls (fields_of T cls ++ if is_local cls then [(scope_field, scope_val kept)] else [])) ;;
  _ <~ ocall (Init cls) (VList (vref cls r :: vs)) ;;
  oret (vref cls r).

Definition init_ (T : table) (cls : string) (this : val) (vs : list val) : D := ocall (Init cls) (VList (this :: vs)).

(** ** What a unit was given to keep *)

Definition found (sc : scope) (k : string) : val := match lookup sc k with Some v => v | None => VUnit end.

Definition sought (T : table) (sc : scope) (k : string) : D :=
  match lookup sc k with
  | Some v => Meaning.held v
  | None => stuck ("a variable that is not in scope: " ++ k)
  end.

Definition assign_sought (T : table) (sc : scope) (k : string) (v : val) : D :=
  match lookup sc k with
  | Some x => set_var T x v
  | None => stuck ("an assignment to what is no variable: " ++ k)
  end.

Definition call_sought (T : table) (sc : scope) (k : string) (vs : list val) : D :=
  match lookup sc k with
  | Some (VCode (Fn d sc' group)) =>
      if existsb by_name (params d) then stuck "an argument taken unevaluated, given evaluated"
      else ocall (Fn d sc' group) (VList vs)
  | Some _ => stuck ("a call of what is no function: " ++ k)
  | None => stuck ("a function that is not in scope: " ++ k)
  end.

Definition function_sought (T : table) (sc : scope) (k : string) : D :=
  match lookup sc k with
  | Some (VCode c) => oret (VCode c)
  | _ => stuck ("a function value that is not in scope: " ++ k)
  end.

(** ** Control *)

Definition return_ (T : table) (v : val) (from : string) : D := Ret (Brk v from).
Definition rethrow (T : table) (x : exn) : D := othrow x.
Definition no_case (T : table) : D := othrow (Machine.Other "scala.MatchError").

(** ** Patterns *)

Definition isa (T : table) (v : val) (t : ty) : D :=
  match instance T Library.supers v t with
  | Some b => oret (VBool b)
  | None => stuck "a pattern on a type that is not a class"
  end.

(** What an extractor gave, taken apart into the `n` parts its pattern has (`Meaning.pmatch_step`, `Unapply`):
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
