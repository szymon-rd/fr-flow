(** Code as data, and what one step of it is.

    A unit of code (a method, the initialiser of a class, a function written in the code, an argument passed by
    name) is a statement (`stmt`). What the code reads of its TASTy is already read: a name is the local it is
    bound to, a field, a method, an object or a definition from outside; an argument is given evaluated or
    kept for later; a pattern is the tests it makes.

    The meaning of a statement is what one step of it does (`step`): a configuration is the statement being
    run, what its locals hold and what is still to do once it gives its result (`frame`); a step gives the
    next configuration (`Tau`), or runs an operation and goes on by what it gave (`Runs`), or ends (`Ends`).
    There is one rule for each form of statement, and none looks inside another statement.

    The operations (`prim`) are the machine's: a field read or written, an object made, a call. What each does
    is said once, in `Prims.v`, as a program of the machine's operations; a step that reaches one runs it.

    `exec` is the configuration run step after step, as a program the machine runs among other threads'. *)

From Stdlib Require Import String List ZArith Bool FunctionalExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Library FrFlow.Code.Outside.
Require FrFlow.Code.Prims.
Import ListNotations.
Open Scope string_scope.
Open Scope meaning_scope.
Set Warnings "-register-all".

(** ** The data *)

(** What a statement names without doing anything: a local, a value written in the code, some of them in
    order, a function or an argument passed by name with the variables it keeps (`more`: and those the unit
    itself was given), or a variable the unit was given. *)
Inductive atom :=
  | AVar (x : string)
  | AVal (v : val)
  | AMany (vs : list atom)
  | AFn (stub : tree) (kept : list (string * atom)) (more : bool)
  | AByName (unit : sym) (kept : list (string * atom)) (more : bool)
  | AFound (key : string).

(** An operation, on what the atoms name. *)
Inductive prim :=
  | POut (s : sym) (on : atom) (targs : list ty) (args : list atom)
  | POwn (s : sym) (on : atom) (targs : list ty) (args : list atom)
  | PEq (a b : atom)
  | PNe (a b : atom)
  | PSame (a b : atom)
  | PIsInstance (a : atom) (t : ty)
  | PAsInstance (a : atom) (t : ty)
  | PIsa (a : atom) (t : ty)
  | PHeld (a : atom)
  | PGetField (a : atom) (name : string)
  | PSetField (a : atom) (name : string) (b : atom)
  | PCallMethod (s : sym) (on : atom) (args : list atom)
  | PModuleObj (cls : string)
  | PNewVar (cls : string) (a : atom)
  | PSetVar (x a : atom)
  | PApply (f : atom) (args : list atom)
  | PConstruct (cls : string) (kept : list (string * atom)) (more : bool) (args : list atom)
  | PInit (cls : string) (this : atom) (args : list atom)
  | PSought (key : string)
  | PAssignSought (key : string) (a : atom)
  | PCallSought (key : string) (args : list atom)
  | PFunctionSought (key : string)
  | PReturn (a : atom) (from : string)
  | PRethrow (thrown : string)
  | PNoCase.

Inductive stmt :=
  | Give (a : atom)                                           (* the result *)
  | Bind (x : string) (p next : stmt)                         (* val x = p ; next *)
  | Let (x : string) (a : atom) (next : stmt)
  | Do (p : prim)
  | Truth (a : atom) (yes no : stmt)                          (* if a then yes else no *)
  | Unapply (n : nat) (a : atom) (names : list string) (found missed : stmt)
  | Share (x : string) (shared next : stmt)                   (* `shared`, under a name `next` uses *)
  | Use (x : string)
  | Stuck (why : string)                                      (* code with no meaning here *)
  | Given (names : list string) (body : stmt)                 (* the unit's arguments, named *)
  | Handle (body : stmt) (handler : option (string * string * stmt)) (last : option stmt)
  | While (c body : stmt)
  | OutLazy (s : sym) (on : atom) (targs : list ty) (args : list (atom + stmt)).

(** ** A configuration *)

(** What the unit was given (the variables it keeps, its arguments) and what its locals hold. *)
Record env := Env {
  e_sc : scope;
  e_args : list val;
  e_vals : scope;
  e_exns : list (string * exn);
  e_shares : list (string * stmt) }.

Fixpoint assoc {A : Type} (xs : list (string * A)) (k : string) : option A :=
  match xs with
  | [] => None
  | (k', a) :: rest => if String.eqb k' k then Some a else assoc rest k
  end.

Definition with_val (r : env) (x : string) (v : val) : env :=
  Env (e_sc r) (e_args r) ((x, v) :: e_vals r) (e_exns r) (e_shares r).
Definition with_exn (r : env) (x : string) (e : exn) : env :=
  Env (e_sc r) (e_args r) (e_vals r) ((x, e) :: e_exns r) (e_shares r).
Definition with_share (r : env) (x : string) (s : stmt) : env :=
  Env (e_sc r) (e_args r) (e_vals r) (e_exns r) ((x, s) :: e_shares r).
Fixpoint with_vals (r : env) (xs : list string) (vs : list val) : env :=
  match xs, vs with
  | x :: xs', v :: vs' => with_vals (with_val r x v) xs' vs'
  | _, _ => r
  end.

Definition kept_scope (r : env) (entries : scope) (more : bool) : scope :=
  (entries ++ (if more then e_sc r else []))%list.

(** What an atom names. *)
Fixpoint aval (r : env) (a : atom) : val :=
  match a with
  | AVar x => match lookup (e_vals r) x with Some v => v | None => VUnit end
  | AVal v => v
  | AMany vs => VList (map (aval r) vs)
  | AFn stub kept more =>
      VCode (Fn stub (kept_scope r (map (fun kv => let '(k, a') := kv in (k, aval r a')) kept) more) [])
  | AByName unit kept more =>
      VCode (Thunk (Ident unit) (kept_scope r (map (fun kv => let '(k, a') := kv in (k, aval r a')) kept) more))
  | AFound key => Prims.found (e_sc r) key
  end.

Definition avals (r : env) (xs : list atom) : list val := map (aval r) xs.

(** An operation with its operands evaluated: each atom, the value it names. *)
Definition ready (r : env) (p : prim) : prim :=
  let v (a : atom) := AVal (aval r a) in
  let vs (xs : list atom) := map v xs in
  let ks (kept : list (string * atom)) := map (fun kv => let '(k, a) := kv in (k, v a)) kept in
  match p with
  | POut s on targs args => POut s (v on) targs (vs args)
  | POwn s on targs args => POwn s (v on) targs (vs args)
  | PEq a b => PEq (v a) (v b)
  | PNe a b => PNe (v a) (v b)
  | PSame a b => PSame (v a) (v b)
  | PIsInstance a t => PIsInstance (v a) t
  | PAsInstance a t => PAsInstance (v a) t
  | PIsa a t => PIsa (v a) t
  | PHeld a => PHeld (v a)
  | PGetField a name => PGetField (v a) name
  | PSetField a name b => PSetField (v a) name (v b)
  | PCallMethod s on args => PCallMethod s (v on) (vs args)
  | PModuleObj cls => PModuleObj cls
  | PNewVar cls a => PNewVar cls (v a)
  | PSetVar x a => PSetVar (v x) (v a)
  | PApply f args => PApply (v f) (vs args)
  | PConstruct cls kept more args => PConstruct cls (ks kept) more (vs args)
  | PInit cls this args => PInit cls (v this) (vs args)
  | PAssignSought key a => PAssignSought key (v a)
  | PCallSought key args => PCallSought key (vs args)
  | PReturn a from => PReturn (v a) from
  | PSought _ | PFunctionSought _ | PRethrow _ | PNoCase => p
  end.
Definition akept (r : env) (kept : list (string * atom)) (more : bool) : scope :=
  kept_scope r (map (fun kv => let '(k, a) := kv in (k, aval r a)) kept) more.

(** What is still to do once the statement being run gives its result, with what the locals held where it was
    begun: a local is in scope where the code binds it, and nowhere else. *)
Inductive frame :=
  | FBind (r : env) (x : string) (next : stmt)
  | FWhileCond (r : env) (c body : stmt)
  | FWhileBody (r : env) (c body : stmt)
  | FTry (r : env) (handler : option (string * string * stmt)) (last : option stmt)
  | FFinally (r : env) (last : option stmt)
  | FAfter (r : env) (o : outcome val)
  | FLazy (r : env) (s : sym) (on : val) (targs : list ty) (flags : list bool) (acc : list val)
      (rest : list (atom + stmt)).

(** What is being done: a statement run, an operation whose operands are evaluated, a result given back, or the
    arguments of a call that takes some unevaluated, each in its turn. *)
Inductive focus :=
  | Code (s : stmt)
  | Ready (p : prim)
  | Back (o : outcome val)
  | Lazy (s : sym) (on : val) (targs : list ty) (flags : list bool) (acc : list val) (rest : list (atom + stmt)).

Record config := Config { c_env : env; c_focus : focus; c_kont : list frame }.

(** ** One step *)

Inductive move :=
  | Tau (c : config)
  | Runs (A : Type) (p : X A) (k : outcome A -> config)
  | Ends (o : outcome val).
Arguments Runs {A} p k.

Section Step.

  Variable T : table.

  (** What an operation does: a program of the machine's operations (`Prims.v`). *)
  Definition does (r : env) (p : prim) : D :=
    match p with
    | POut s on targs args => Prims.out T s (aval r on) targs (avals r args)
    | POwn s on targs args => Prims.own T s (aval r on) targs (avals r args)
    | PEq a b => Prims.eq_ T (aval r a) (aval r b)
    | PNe a b => Prims.ne_ T (aval r a) (aval r b)
    | PSame a b => Prims.same_ T (aval r a) (aval r b)
    | PIsInstance a t => Prims.is_instance T (aval r a) t
    | PAsInstance a t => Prims.as_instance T (aval r a) t
    | PIsa a t => Prims.isa T (aval r a) t
    | PHeld a => Prims.held T (aval r a)
    | PGetField a name => Prims.get_field T (aval r a) name
    | PSetField a name b => Prims.set_field T (aval r a) name (aval r b)
    | PCallMethod s on args => Prims.call_method T s (aval r on) (avals r args)
    | PModuleObj cls => Prims.module_obj T cls
    | PNewVar cls a => Prims.new_var T cls (aval r a)
    | PSetVar x a => Prims.set_var T (aval r x) (aval r a)
    | PApply f args => Prims.apply_ T (aval r f) (avals r args)
    | PConstruct cls kept more args => Prims.construct_ T cls (akept r kept more) (avals r args)
    | PInit cls this args => Prims.init_ T cls (aval r this) (avals r args)
    | PSought key => Prims.sought T (e_sc r) key
    | PAssignSought key a => Prims.assign_sought T (e_sc r) key (aval r a)
    | PCallSought key args => Prims.call_sought T (e_sc r) key (avals r args)
    | PFunctionSought key => Prims.function_sought T (e_sc r) key
    | PReturn a from => Prims.return_ T (aval r a) from
    | PRethrow thrown =>
        match assoc (e_exns r) thrown with
        | Some x => Prims.rethrow T x
        | None => stuck "what was thrown, where nothing was"
        end
    | PNoCase => Prims.no_case T
    end.

  Definition back (r : env) (o : outcome val) (K : list frame) : config := Config r (Back o) K.
  Definition run (r : env) (s : stmt) (K : list frame) : config := Config r (Code s) K.

  (** Code with no meaning, reached: whatever it gives is given on. *)
  Definition lost (r : env) (why : string) (K : list frame) : move := Runs (stuck why) (fun o => back r o K).

  (** A statement, run. *)
  Definition step_code (r : env) (s : stmt) (K : list frame) : move :=
    match s with
    | Give a => Tau (back r (Ok (aval r a)) K)
    | Bind x p next => Tau (run r p (FBind r x next :: K))
    | Let x a next => Tau (run (with_val r x (aval r a)) next K)
    | Do p => Tau (Config r (Ready (ready r p)) K)
    | Truth a yes no =>
        match aval r a with
        | VBool true => Tau (run r yes K)
        | VBool false => Tau (run r no K)
        | _ => lost r "a condition that gave no truth value" K
        end
    | Unapply n a names found missed =>
        Runs (Prims.unapplied T n (aval r a)) (fun o =>
          match o with
          | Ok (Some parts) =>
              if Nat.eqb (List.length parts) (List.length names)
              then run (with_vals r names parts) found K
              else run r (Stuck "a pattern with more or fewer parts than the value") K
          | Ok None => run r missed K
          | Exc x => back r (Exc x) K
          | Brk v from => back r (Brk v from) K
          end)
    | Share x shared next => Tau (run (with_share r x shared) next K)
    | Use x =>
        match assoc (e_shares r) x with
        | Some shared => Tau (run r shared K)
        | None => lost r "a name of nothing shared" K
        end
    | Stuck why => lost r why K
    | Given names body =>
        if Nat.eqb (List.length (e_args r)) (List.length names)
        then Tau (run (with_vals r names (e_args r)) body K)
        else lost r "a call given other than what the definition takes" K
    | Handle body handler last => Tau (run r body (FTry r handler last :: K))
    | While c body => Tau (run r c (FWhileCond r c body :: K))
    | OutLazy s on targs args =>
        match s with
        | Member owner name signature =>
            match Outside.outside owner name signature with
            | Some p => Tau (Config r (Lazy s (aval r on) targs (p_lazy p) [] args) K)
            | None => lost r ("a definition from outside with no meaning here: " ++ owner ++ "." ++ name) K
            end
        | _ => lost r "a definition from outside that is no member" K
        end
    end.

  (** A result given back to what was waiting for it, where the locals are what they were there. *)
  Definition step_back (o : outcome val) (K : list frame) : move :=
    match K with
    | [] => Ends o
    | FBind r x next :: K' =>
        match o with
        | Ok v => Tau (run (with_val r x v) next K')
        | _ => Tau (back r o K')
        end
    | FWhileCond r c body :: K' =>
        match o with
        | Ok (VBool true) => Tau (run r body (FWhileBody r c body :: K'))
        | Ok (VBool false) => Tau (back r (Ok VUnit) K')
        | Ok _ => lost r "a condition that gave no truth value" K'
        | _ => Tau (back r o K')
        end
    | FWhileBody r c body :: K' =>
        match o with
        | Ok _ => Tau (run r (While c body) K')
        | _ => Tau (back r o K')
        end
    | FTry r handler last :: K' =>
        match o, handler with
        | Exc x, Some (thrown, caught, h) =>
            Runs (exn_val x) (fun o' =>
              match o' with
              | Ok v => run (with_val (with_exn r thrown x) caught v) h (FFinally r last :: K')
              | _ => back r o' (FFinally r last :: K')
              end)
        | _, _ => Tau (back r o (FFinally r last :: K'))
        end
    | FFinally r last :: K' =>
        match last with
        | None => Tau (back r o K')
        | Some f => Tau (run r f (FAfter r o :: K'))
        end
    | FAfter r kept :: K' =>
        match o with
        | Ok _ => Tau (back r kept K')
        | _ => Tau (back r o K')
        end
    | FLazy r s on targs flags acc rest :: K' =>
        match o with
        | Ok v => Tau (Config r (Lazy s on targs flags (v :: acc) rest) K')
        | _ => Tau (back r o K')
        end
    end.

  (** The arguments of a call that takes some unevaluated: the next one, or the call. *)
  Definition step_lazy (r : env) (s : sym) (on : val) (targs : list ty) (flags : list bool) (acc : list val)
      (rest : list (atom + stmt)) (K : list frame) : move :=
    match rest with
    | [] =>
        match s with
        | Member owner name signature =>
            match Outside.outside owner name signature with
            | Some p => Runs (p_run p (Prims.context T) on targs (rev acc)) (fun o => back r o K)
            | None => lost r "a definition from outside with no meaning here" K
            end
        | _ => lost r "a definition from outside that is no member" K
        end
    | a :: rest' =>
        match flags, a with
        | true :: flags', inl kept => Tau (Config r (Lazy s on targs flags' (aval r kept :: acc) rest') K)
        | false :: flags', inr d => Tau (run r d (FLazy r s on targs flags' acc rest' :: K))
        | [], inr d => Tau (run r d (FLazy r s on targs [] acc rest' :: K))
        | _, _ => lost r "an argument given otherwise than the definition takes it" K
        end
    end.

  Definition step (c : config) : move :=
    match c with
    | Config r (Code s) K => step_code r s K
    | Config r (Ready p) K => Runs (does r p) (fun o => back r o K)
    | Config _ (Back o) K => step_back o K
    | Config r (Lazy s on targs flags acc rest) K => step_lazy r s on targs flags acc rest K
    end.

  (** ** A configuration run *)

  Definition node (m : move) : Machine.P code obj (config + outcome val) :=
    match m with
    | Tau c => Ret (inl c)
    | Runs p k => pbind p (fun o => Ret (inl (k o)))
    | Ends o => Ret (inr o)
    end.

  Definition turn (c : config) : Machine.P code obj (config + outcome val) := node (step c).

  (** Step after step, to the result. *)
  Definition exec (c : config) : D := Iter turn c (fun o => Ret o).

  (** At the head of a loop: where a walk through the code stops, for what holds at each turn to be said. *)
  Definition at_loop (c : config) : bool :=
    match c with Config _ (Code (While _ _)) _ => true | _ => false end.

  (** Some steps taken at once: those that run no operation, up to the first that does, or to a loop. *)
  Fixpoint turns {A : Type} (n : nat) (c : config) (k : outcome val -> Machine.P code obj A)
      : Machine.P code obj A :=
    match n with
    | O => Iter turn c k
    | S n' =>
        if at_loop c then Iter turn c k else
        match step c with
        | Tau c' => turns n' c' k
        | Runs p g => pbind p (fun o => Iter turn (g o) k)
        | Ends o => k o
        end
    end.

  (** A step that only moves data, whatever the values are: it binds a local, evaluates the operands of an
      operation, or hands a result back. The others run an operation, take a branch on a value, begin a loop, or
      look a definition from outside up. *)
  Definition silent (c : config) : bool :=
    match c with
    | Config _ (Code (Give _ | Bind _ _ _ | Let _ _ _ | Do _ | Share _ _ _ | Use _ | Handle _ _ _)) _ => true
    | Config _ (Code _ | Ready _) _ => false
    | Config _ (Back _) (FWhileCond _ _ _ :: _) => false
    | Config _ (Back _) _ => true
    | Config _ (Lazy _ _ _ _ _ rest) _ => match rest with [] => false | _ => true end
    end.

  (** The steps that only move data, taken: where the code is once they are. *)
  Fixpoint skip (n : nat) (c : config) : config :=
    match n with
    | O => c
    | S n' =>
        if silent c then
          match step c with
          | Tau c' => skip n' c'
          | _ => c
          end
        else c
    end.

End Step.

(** Two programs one after the other, then a third: the first, then the two others one after the other. *)
Lemma pbind_pbind {A B C : Type} (p : Machine.P code obj A) (f : A -> Machine.P code obj B)
    (g : B -> Machine.P code obj C) :
  pbind (pbind p f) g = pbind p (fun a => pbind (f a) g).
Proof.
  induction p; cbn; try reflexivity; f_equal; apply functional_extensionality; intro; auto.
Qed.

(** ** The units of some code *)

Definition program : Type := Machine.P code obj (Machine.res code obj).

(** The statements of some code: a method by its definition, an initialiser by its class, a value of a class
    that is computed once by its definition, a function and an argument passed by name by the unit's name,
    which the value holds in the place of a body. *)
Record units := Units {
  u_method : sym -> option stmt;
  u_init : string -> option stmt;
  u_lazy : sym -> option stmt;
  u_function : sym -> option stmt;
  u_by_name : sym -> option stmt }.

(** A unit begun: on an object, with what it keeps; or with the variables a function value holds. *)
Definition begun (this : option val) (sc : scope) (args : list val) (s : stmt) : config :=
  Config (Env sc args (match this with Some on => [("this", on)] | None => [] end) [] []) (Code s) [].

Definition on_object (T : table) (on : val) (args : list val) (s : stmt) : D :=
  sc <~ Prims.captured T on ;; exec T (begun (Some on) sc args s).

(** A member of an object, called. A method is the statement of the definition the object's class has for
    it. A value of the class is read; one computed once is computed by its statement the first time. A function
    used as an object with one method is called. Where the code has no statement for it, anything may happen. *)
Definition member (T : table) (u : units) (s : sym) (on : val) (args : list val) : program :=
  match on with
  | VCode f => Call f (VList args) (fun r => Ret r)
  | _ =>
      match class_of_object on with
      | Some cls =>
          match impl T cls s with
          | Some d =>
              match u_method u (def_sym d) with
              | Some b => leave (key (def_sym d)) (on_object T on args b)
              | None => chaos_res (cat "a method the code has no statement for: " (key s))
              end
          | None =>
              let name := match s with Member _ n _ => n | _ => "" end in
              match named T cls name, on with
              | Some (ValDef x flags _ (Some _)), VObj (Ref _ r) =>
                  if flagged "Lazy" flags then
                    match u_lazy u x with
                    | Some b => leave "" (lazily r name OfMember (on_object T on [] b))
                    | None => chaos_res (cat "a value computed once that the code has no statement for: " (key s))
                    end
                  else leave "" (get_field on name)
              | Some (ValDef _ _ _ None), _ => leave "" (get_field on name)
              | _, _ => chaos_res (cat "a method the object's class does not have: " (key s))
              end
          end
      | None => chaos_res (cat "a method of the program called on what is no object of it: " (key s))
      end
  end.

(** What a call runs: the statement of its unit, run step after step. *)
Definition bodies (T : table) (u : units) (c : code) : option (val -> program) :=
  match c with
  | Method s => Some (fun arg =>
      match arg with
      | VList (on :: args) => member T u s on args
      | _ => chaos_res "a method called on nothing"
      end)
  | Bound s on => Some (fun _ => member T u s on [])
  | Init cls => option_map (fun b arg =>
      match arg with
      | VList (this :: args) => leave "" (on_object T this args b)
      | _ => chaos_res "an initialiser called on no object"
      end) (u_init u cls)
  | Fn d sc _ =>
      match body_of d with
      | Some (Ident s) => option_map (fun b arg =>
          leave (key (def_sym d)) (exec T (begun None sc (match arg with VList vs => vs | _ => [] end) b)))
          (u_function u s)
      | _ => None
      end
  | Thunk (Ident s) sc => option_map (fun b _ => leave "" (exec T (begun None sc [] b))) (u_by_name u s)
  | _ => None
  end.
