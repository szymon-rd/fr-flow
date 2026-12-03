(** Code in A-normal form, as data, and what one step of it is.

    Each method, initialiser of a class, lambda and argument passed by name of the code is a function (`func`):
    its parameters and a statement (`stmt`). What the code reads of its TASTy is already read: a name is the
    local it is bound to, a field, a method, an object or a definition from outside; an argument is given
    evaluated or as a thunk; a pattern is the tests it makes.

    The statements are in A-normal form (Flanagan, Sabry, Duba and Felleisen, PLDI 1993; with nested `Bind`s it
    is the monadic normal form of Danvy, 2003): the operands of an operation are values (`atom`), and the order
    of evaluation is the order of `Bind`. `Return` and `Bind` are the unit and the bind of a monad; `Op` is one
    operation; `Join` and `Jump` are a join point and a jump to it.

    The meaning of a statement is what one step of it does (`step`), as an abstract machine in the CEK style: a
    configuration is an environment (`env`), what is being done (`focus`: a statement to evaluate, `Eval`; an
    operation to execute, `Exec`; a result to continue with, `Cont`) and a continuation (a stack of `frame`s).
    A step gives the next configuration (`Tau`), or runs an operation and goes on by what it gave (`Eff`), or
    ends (`Halt`). There is one rule for each form of statement, and none looks inside another statement. A
    variable that is not in scope is no value: a step that needs one goes wrong.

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
    order, a closure or a thunk with the variables it captures (`more`: and those the function that makes it
    captured itself), or a captured variable. *)
Inductive atom :=
  | AVar (x : string)
  | AVal (v : val)
  | AList (vs : list atom)
  | AClosure (stub : tree) (captures : list (string * atom)) (more : bool)
  | AThunk (function : sym) (captures : list (string * atom)) (more : bool)
  | ACaptured (key : string).

(** An operation, on what the atoms name. *)
Inductive prim :=
  | PCallExtern (s : sym) (on : atom) (targs : list ty) (args : list atom)
  | PCallOverride (s : sym) (on : atom) (targs : list ty) (args : list atom)
  | PEq (a b : atom)
  | PNe (a b : atom)
  | PRefEq (a b : atom)
  | PInstanceOf (a : atom) (t : ty)
  | PCast (a : atom) (t : ty)
  | PGetVar (a : atom)
  | PGetField (a : atom) (name : string)
  | PSetField (a : atom) (name : string) (b : atom)
  | PCallMethod (s : sym) (on : atom) (args : list atom)
  | PModule (cls : string)
  | PNewVar (cls : string) (a : atom)
  | PSetVar (x a : atom)
  | PApply (f : atom) (args : list atom)
  | PNew (cls : string) (captures : list (string * atom)) (more : bool) (args : list atom)
  | PInit (cls : string) (this : atom) (args : list atom)
  | PReturnFrom (a : atom) (from : string)
  | PRethrow (thrown : string)
  | PMatchError.

Inductive stmt :=
  | Return (a : atom)                                       (* the result: the unit of the monad *)
  | Bind (x : string) (p next : stmt)                       (* val x = p ; next *)
  | Op (p : prim)                                           (* one operation *)
  | If (a : atom) (yes no : stmt)
  | Unapply (n : nat) (a : atom) (names : list string) (found missed : stmt)
  | Join (x : string) (shared next : stmt)                  (* a join point: `shared`, under a name `next` jumps to *)
  | Jump (x : string)
  | Abort (why : string)                                    (* code with no meaning here: anything may happen *)
  | Try (body : stmt) (handler : option (string * string * stmt)) (finalizer : option stmt)
  | While (c body : stmt).

(** ** A configuration *)

(** A join point in scope: the statement, with the locals and the caught exceptions of the place it was declared
    at. A jump to it runs the statement there: a join point is lexically scoped. *)
Definition join : Type := (scope * list (string * exn) * stmt)%type.

(** The environment: the variables the function captures, what its locals hold, the exceptions its handlers caught
    and the join points in scope. *)
Record env := Env {
  e_captured : scope;
  e_locals : scope;
  e_exns : list (string * exn);
  e_joins : list (string * join) }.

Fixpoint assoc {A : Type} (xs : list (string * A)) (k : string) : option A :=
  match xs with
  | [] => None
  | (k', a) :: rest => if String.eqb k' k then Some a else assoc rest k
  end.

Definition with_val (r : env) (x : string) (v : val) : env :=
  Env (e_captured r) ((x, v) :: e_locals r) (e_exns r) (e_joins r).
Definition with_exn (r : env) (x : string) (e : exn) : env :=
  Env (e_captured r) (e_locals r) ((x, e) :: e_exns r) (e_joins r).
Definition with_join (r : env) (x : string) (s : stmt) : env :=
  Env (e_captured r) (e_locals r) (e_exns r) ((x, (e_locals r, e_exns r, s)) :: e_joins r).

(** The join point of a name, and the join points that were in scope where it was declared. *)
Fixpoint joined (js : list (string * join)) (x : string) : option (join * list (string * join)) :=
  match js with
  | [] => None
  | (x', j) :: rest => if String.eqb x' x then Some (j, rest) else joined rest x
  end.

Fixpoint with_vals (r : env) (xs : list string) (vs : list val) : env :=
  match xs, vs with
  | x :: xs', v :: vs' => with_vals (with_val r x v) xs' vs'
  | _, _ => r
  end.

Definition captured_scope (r : env) (entries : scope) (more : bool) : scope :=
  (entries ++ (if more then e_captured r else []))%list.

(** What an atom names. *)
Fixpoint eval_atom (r : env) (a : atom) : val :=
  match a with
  | AVar x => match lookup (e_locals r) x with Some v => v | None => VUnit end   (* in scope: `bound` *)
  | AVal v => v
  | AList vs => VList (map (eval_atom r) vs)
  | AClosure stub captures more =>
      let entries := map (fun kv => let '(k, a') := kv in (k, eval_atom r a')) captures in
      VCode (Fn stub (captured_scope r entries more) [])
  | AThunk function captures more =>
      let entries := map (fun kv => let '(k, a') := kv in (k, eval_atom r a')) captures in
      VCode (Thunk (Ident function) (captured_scope r entries more))
  | ACaptured key => Prims.captured_value (e_captured r) key
  end.

Definition eval_atoms (r : env) (xs : list atom) : list val := map (eval_atom r) xs.

(** Whether every variable an atom names is in scope. A step that evaluates an atom that names a variable out
    of scope goes wrong (`step_eval`): `eval_atom` is asked for no such atom. *)
Fixpoint bound (r : env) (a : atom) : bool :=
  match a with
  | AVar x => match lookup (e_locals r) x with Some _ => true | None => false end
  | AVal _ => true
  | AList vs => forallb (bound r) vs
  | AClosure _ kept _ | AThunk _ kept _ => forallb (fun kv => let '(_, a') := kv in bound r a') kept
  | ACaptured key => match lookup (e_captured r) key with Some _ => true | None => false end
  end.

(** The atoms an operation is on. *)
Definition prim_atoms (p : prim) : list atom :=
  match p with
  | PCallExtern _ on _ args | PCallOverride _ on _ args | PCallMethod _ on args | PApply on args
  | PInit _ on args => on :: args
  | PEq a b | PNe a b | PRefEq a b | PSetField a _ b | PSetVar a b => [a; b]
  | PInstanceOf a _ | PCast a _ | PGetVar a | PGetField a _ | PNewVar _ a | PReturnFrom a _ => [a]
  | PNew _ kept _ args => (map snd kept ++ args)%list
  | PModule _ | PRethrow _ | PMatchError => []
  end.

(** An operation with its operands evaluated: each atom, the value it names. *)
Definition eval_prim (r : env) (p : prim) : prim :=
  let v (a : atom) := AVal (eval_atom r a) in
  let vs (xs : list atom) := map v xs in
  let ks (kept : list (string * atom)) := map (fun kv => let '(k, a) := kv in (k, v a)) kept in
  match p with
  | PCallExtern s on targs args => PCallExtern s (v on) targs (vs args)
  | PCallOverride s on targs args => PCallOverride s (v on) targs (vs args)
  | PEq a b => PEq (v a) (v b)
  | PNe a b => PNe (v a) (v b)
  | PRefEq a b => PRefEq (v a) (v b)
  | PInstanceOf a t => PInstanceOf (v a) t
  | PCast a t => PCast (v a) t
  | PGetVar a => PGetVar (v a)
  | PGetField a name => PGetField (v a) name
  | PSetField a name b => PSetField (v a) name (v b)
  | PCallMethod s on args => PCallMethod s (v on) (vs args)
  | PModule cls => PModule cls
  | PNewVar cls a => PNewVar cls (v a)
  | PSetVar x a => PSetVar (v x) (v a)
  | PApply f args => PApply (v f) (vs args)
  | PNew cls kept more args => PNew cls (ks kept) more (vs args)
  | PInit cls this args => PInit cls (v this) (vs args)
  | PReturnFrom a from => PReturnFrom (v a) from
  | PRethrow _ | PMatchError => p
  end.
Definition eval_captures (r : env) (kept : list (string * atom)) (more : bool) : scope :=
  captured_scope r (map (fun kv => let '(k, a) := kv in (k, eval_atom r a)) kept) more.

(** A frame of the continuation: what is still to do once the statement being evaluated gives its result, with
    the environment of the place it was pushed at. A local is in scope where the code binds it, and nowhere
    else. *)
Inductive frame :=
  | FBind (r : env) (x : string) (next : stmt)
  | FWhileCond (r : env) (c body : stmt)
  | FWhileBody (r : env) (c body : stmt)
  | FTry (r : env) (handler : option (string * string * stmt)) (last : option stmt)
  | FFinally (r : env) (last : option stmt)
  | FRestore (r : env) (o : outcome val).

(** What is being done: a statement evaluated, an operation executed (its operands are evaluated), or the
    continuation resumed with a result. *)
Inductive focus :=
  | Eval (s : stmt)
  | Exec (p : prim)
  | Cont (o : outcome val).

Record config := Config { c_env : env; c_focus : focus; c_kont : list frame }.

(** ** One step *)

Inductive move :=
  | Tau (c : config)
  | Eff (A : Type) (p : X A) (k : outcome A -> config)
  | Halt (o : outcome val).
Arguments Eff {A} p k.

Section Step.

  Variable T : table.

  (** What an operation does: a program of the machine's operations (`Prims.v`). *)
  Definition exec_prim (r : env) (p : prim) : D :=
    match p with
    | PCallExtern s on targs args => Prims.call_extern T s (eval_atom r on) targs (eval_atoms r args)
    | PCallOverride s on targs args => Prims.call_override T s (eval_atom r on) targs (eval_atoms r args)
    | PEq a b => Prims.eq_ T (eval_atom r a) (eval_atom r b)
    | PNe a b => Prims.ne_ T (eval_atom r a) (eval_atom r b)
    | PRefEq a b => Prims.ref_eq T (eval_atom r a) (eval_atom r b)
    | PInstanceOf a t => Prims.instance_of T (eval_atom r a) t
    | PCast a t => Prims.cast T (eval_atom r a) t
    | PGetVar a => Prims.get_var T (eval_atom r a)
    | PGetField a name => Prims.get_field T (eval_atom r a) name
    | PSetField a name b => Prims.set_field T (eval_atom r a) name (eval_atom r b)
    | PCallMethod s on args => Prims.call_method T s (eval_atom r on) (eval_atoms r args)
    | PModule cls => Prims.module_obj T cls
    | PNewVar cls a => Prims.new_var T cls (eval_atom r a)
    | PSetVar x a => Prims.set_var T (eval_atom r x) (eval_atom r a)
    | PApply f args => Prims.apply_ T (eval_atom r f) (eval_atoms r args)
    | PNew cls kept more args => Prims.new_ T cls (eval_captures r kept more) (eval_atoms r args)
    | PInit cls this args => Prims.init_ T cls (eval_atom r this) (eval_atoms r args)
    | PReturnFrom a from => Prims.return_from T (eval_atom r a) from
    | PRethrow thrown =>
        match assoc (e_exns r) thrown with
        | Some x => Prims.rethrow T x
        | None => stuck "what was thrown, where nothing was"
        end
    | PMatchError => Prims.match_error T
    end.

  Definition cont (r : env) (o : outcome val) (K : list frame) : config := Config r (Cont o) K.
  Definition run (r : env) (s : stmt) (K : list frame) : config := Config r (Eval s) K.

  (** Code with no meaning, reached: the run has gone wrong (`stuck`, the machine's `Chaos`). *)
  Definition abort (r : env) (why : string) (K : list frame) : move := Eff (stuck why) (fun o => cont r o K).

  Definition unbound (r : env) (K : list frame) : move := abort r "a variable that is not in scope" K.

  (** A statement, evaluated. *)
  Definition step_eval (r : env) (s : stmt) (K : list frame) : move :=
    match s with
    | Return a => if bound r a then Tau (cont r (Ok (eval_atom r a)) K) else unbound r K
    | Bind x p next => Tau (run r p (FBind r x next :: K))
    | Op p => if forallb (bound r) (prim_atoms p) then Tau (Config r (Exec (eval_prim r p)) K) else unbound r K
    | If a yes no =>
        if negb (bound r a) then unbound r K else
        match eval_atom r a with
        | VBool true => Tau (run r yes K)
        | VBool false => Tau (run r no K)
        | _ => abort r "a condition that gave no truth value" K
        end
    | Unapply n a names found missed =>
        if negb (bound r a) then unbound r K else
        Eff (Prims.unapplied T n (eval_atom r a)) (fun o =>
          match o with
          | Ok (Some parts) =>
              if Nat.eqb (List.length parts) (List.length names)
              then run (with_vals r names parts) found K
              else run r (Abort "a pattern with more or fewer parts than the value") K
          | Ok None => run r missed K
          | Exc x => cont r (Exc x) K
          | Brk v from => cont r (Brk v from) K
          end)
    | Join x shared next => Tau (run (with_join r x shared) next K)
    | Jump x =>
        match joined (e_joins r) x with
        | Some ((locals, exns, shared), joins) => Tau (run (Env (e_captured r) locals exns joins) shared K)
        | None => abort r "a jump to no join point" K
        end
    | Abort why => abort r why K
    | Try body handler last => Tau (run r body (FTry r handler last :: K))
    | While c body => Tau (run r c (FWhileCond r c body :: K))
    end.

  (** The continuation resumed with a result: the top frame takes it, in the environment the frame holds. *)
  Definition step_cont (o : outcome val) (K : list frame) : move :=
    match K with
    | [] => Halt o
    | FBind r x next :: K' =>
        match o with
        | Ok v => Tau (run (with_val r x v) next K')
        | _ => Tau (cont r o K')
        end
    | FWhileCond r c body :: K' =>
        match o with
        | Ok (VBool true) => Tau (run r body (FWhileBody r c body :: K'))
        | Ok (VBool false) => Tau (cont r (Ok VUnit) K')
        | Ok _ => abort r "a condition that gave no truth value" K'
        | _ => Tau (cont r o K')
        end
    | FWhileBody r c body :: K' =>
        match o with
        | Ok _ => Tau (run r (While c body) K')
        | _ => Tau (cont r o K')
        end
    | FTry r handler last :: K' =>
        match o, handler with
        | Exc x, Some (thrown, caught, h) =>
            Eff (exn_val x) (fun o' =>
              match o' with
              | Ok v => run (with_val (with_exn r thrown x) caught v) h (FFinally r last :: K')
              | _ => cont r o' (FFinally r last :: K')
              end)
        | _, _ => Tau (cont r o (FFinally r last :: K'))
        end
    | FFinally r last :: K' =>
        match last with
        | None => Tau (cont r o K')
        | Some f => Tau (run r f (FRestore r o :: K'))
        end
    | FRestore r kept :: K' =>
        match o with
        | Ok _ => Tau (cont r kept K')
        | _ => Tau (cont r o K')
        end
    end.

  Definition step (c : config) : move :=
    match c with
    | Config r (Eval s) K => step_eval r s K
    | Config r (Exec p) K => Eff (exec_prim r p) (fun o => cont r o K)
    | Config _ (Cont o) K => step_cont o K
    end.

  (** ** A configuration run *)

  Definition node (m : move) : Machine.P code obj (config + outcome val) :=
    match m with
    | Tau c => Ret (inl c)
    | Eff p k => pbind p (fun o => Ret (inl (k o)))
    | Halt o => Ret (inr o)
    end.

  Definition turn (c : config) : Machine.P code obj (config + outcome val) := node (step c).

  (** Step after step, to the result. *)
  Definition exec (c : config) : D := Iter turn c (fun o => Ret o).

  (** At the head of a loop: where a walk through the code stops, for what holds at each turn to be said. *)
  Definition at_loop (c : config) : bool :=
    match c with Config _ (Eval (While _ _)) _ => true | _ => false end.

  (** Some steps taken at once: those that run no operation, up to the first that does, or to a loop. *)
  Fixpoint turns {A : Type} (n : nat) (c : config) (k : outcome val -> Machine.P code obj A)
      : Machine.P code obj A :=
    match n with
    | O => Iter turn c k
    | S n' =>
        if at_loop c then Iter turn c k else
        match step c with
        | Tau c' => turns n' c' k
        | Eff p g => pbind p (fun o => Iter turn (g o) k)
        | Halt o => k o
        end
    end.

  (** A step that only moves data, whatever the values are: it pushes a frame, evaluates the operands of an
      operation, declares a join point or jumps to one, or resumes the continuation with a result. The others
      run an operation, take a branch on a value or begin a loop. *)
  Definition silent (c : config) : bool :=
    match c with
    | Config _ (Eval (Return _ | Bind _ _ _ | Op _ | Join _ _ _ | Jump _ | Try _ _ _)) _ => true
    | Config _ (Eval _ | Exec _) _ => false
    | Config _ (Cont _) (FWhileCond _ _ _ :: _) => false
    | Config _ (Cont _) _ => true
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

  (** What a configuration is after one step, with what follows the function. *)
  Definition stepped {A : Type} (c : config) (k : outcome val -> Machine.P code obj A) : Machine.P code obj A :=
    match step c with
    | Tau c' => Iter turn c' k
    | Eff p g => pbind p (fun o => Iter turn (g o) k)
    | Halt o => k o
    end.

End Step.

(** Two programs one after the other, then a third: the first, then the two others one after the other. *)
Lemma pbind_pbind {A B C : Type} (p : Machine.P code obj A) (f : A -> Machine.P code obj B)
    (g : B -> Machine.P code obj C) :
  pbind (pbind p f) g = pbind p (fun a => pbind (f a) g).
Proof.
  induction p; cbn; try reflexivity; f_equal; apply functional_extensionality; intro; auto.
Qed.

(** A turn of the loop that runs a configuration is one step of it. *)
Lemma unfold_turn (T : table) {A : Type} (c : config) (k : outcome val -> Machine.P code obj A) :
  unfold_iter (turn T) c k = stepped T c k.
Proof.
  unfold unfold_iter, turn, stepped. destruct (step T c) as [c' | B p g | o]; cbn; try reflexivity.
  rewrite pbind_pbind. reflexivity.
Qed.

(** ** The functions of some code *)

Definition program : Type := Machine.P code obj (Machine.res code obj).

(** A function of the code: its parameters, and its body. *)
Record func := Func { f_params : list string; f_body : stmt }.

(** The functions of some code, as a table: each method with its definition's name, each initialiser with its
    class, each value of a class that is computed once with its definition's name, each lambda and each thunk
    with the function's name, which the value holds in the place of a body. *)
Record functions := Functions {
  code_methods : list (sym * func);
  code_initialisers : list (string * func);
  code_lazy_values : list (sym * func);
  code_lambdas : list (sym * func);
  code_thunks : list (sym * func) }.

(** The function a table has under a name: the first. *)
Fixpoint listed {K : Type} (same : K -> K -> bool) (name : K) (entries : list (K * func)) : option func :=
  match entries with
  | [] => None
  | (k, f) :: rest => if same name k then Some f else listed same name rest
  end.

Definition fn_method (u : functions) (s : sym) : option func := listed sym_eqb s (code_methods u).
Definition fn_init (u : functions) (cls : string) : option func := listed String.eqb cls (code_initialisers u).
Definition fn_lazy (u : functions) (s : sym) : option func := listed sym_eqb s (code_lazy_values u).
Definition fn_lambda (u : functions) (s : sym) : option func := listed sym_eqb s (code_lambdas u).
Definition fn_thunk (u : functions) (s : sym) : option func := listed sym_eqb s (code_thunks u).

(** The names a generated file gives the classes of the code and their methods (`CodeNames`), unfolded where a
    proof enters a method (`Alone.alone_enter`). *)
Create HintDb frflow_code.

(** The initial configuration of a function: on an object, with what it captures; or with the variables a function
    value holds. Its parameters are bound to the arguments. *)
Definition initial (this : option val) (sc : scope) (args : list val) (f : func) : config :=
  let r := Env sc (match this with Some on => [("this", on)] | None => [] end) [] [] in
  if Nat.eqb (List.length args) (List.length (f_params f))
  then Config (with_vals r (f_params f) args) (Eval (f_body f)) []
  else Config r (Eval (Abort "a call given other than what the definition takes")) [].

Definition on_object (T : table) (on : val) (args : list val) (s : func) : D :=
  sc <~ Prims.captured T on ;; exec T (initial (Some on) sc args s).

(** A member of an object, called. A method is the function of the definition the object's class has for it.
    A value of the class is read; one computed once is computed by its function the first time. A closure used
    as an object with one method is called. Where the code has no function for it, anything may happen. *)
Definition member (T : table) (u : functions) (s : sym) (on : val) (args : list val) : program :=
  match on with
  | VCode f => Call f (VList args) (fun r => Ret r)
  | _ =>
      match class_of_object on with
      | Some cls =>
          match impl T cls s with
          | Some d =>
              match fn_method u (def_sym d) with
              | Some b => leave (key (def_sym d)) (on_object T on args b)
              | None => chaos_res (cat "a method the code has no statement for: " (key s))
              end
          | None =>
              let name := match s with Member _ n _ => n | _ => "" end in
              match named T cls name, on with
              | Some (ValDef x flags _ (Some _)), VObj (Ref _ r) =>
                  if flagged "Lazy" flags then
                    match fn_lazy u x with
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

(** What a call runs: the function it names, run step after step. *)
Definition bodies (T : table) (u : functions) (c : code) : option (val -> program) :=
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
      end) (fn_init u cls)
  | Fn d sc _ =>
      match body_of d with
      | Some (Ident s) => option_map (fun b arg =>
          leave (key (def_sym d)) (exec T (initial None sc (match arg with VList vs => vs | _ => [] end) b)))
          (fn_lambda u s)
      | _ => None
      end
  | Thunk (Ident s) sc => option_map (fun b _ => leave "" (exec T (initial None sc [] b))) (fn_thunk u s)
  | _ => None
  end.
