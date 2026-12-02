# Tutorial: a claim about a unit of code, and its proof

This tutorial shows how to state a claim about one unit of code (a method) and prove it by hand in the
separation logic of `FrFlow/Sep`. It assumes [CODE.md](CODE.md) sections 4 and 5 (statements, the step
function).

Every proof shown is in `modules/project/src/test/resources/rocq/Tutorial.v` or `Deposit.v`, over the units
generated from the sample classes (`Samples.v`). `SepLogicSuite` checks them.

## 1. Scope

| Covered | Not covered |
|---|---|
| a claim about what one unit returns and what it does to the objects it is given | a node of a model: those are proven over histories ([EXECUTIONS.md](EXECUTIONS.md), CODE.md 14.2) |
| code that computes, branches, reads and writes fields, uses local `var`s, loops | calls between units of the code (section 10) |
| | termination: a claim says what holds if the unit returns |

## 2. Setup

1. Install Iris once: `bin/setup-iris.sh`.
2. The units of the sample classes are in `modules/project/src/test/resources/rocq/Samples.v`. To get the unit
   of a method of your own, add the method to a class in
   `modules/project/src/test/scala/frflow/project/rocq/samples/` and regenerate:
   ```bash
   FRFLOW_ROCQ_WRITE=1 sbt "project/testOnly frflow.project.rocq.StagedSuite"
   ```
3. Write lemmas in a file that starts as `Tutorial.v` does:
   ```coq
   From iris.proofmode Require Import proofmode.
   From Stdlib Require Import String List ZArith Lia.
   From FrFlow.Jvm Require Import Prog Machine.
   From FrFlow.Scala Require Import Tree Program Table Value Meaning.
   From FrFlow.Code Require Import Conforms.
   From FrFlow.Code Require Ir.
   From FrFlow.Sep Require Import Code.
   Require Import Samples.Statements.

   Section tutorial.
     Context `{!jvmGS code obj Σ}.
     Context (T : table) (known : classes).
     Context (named : String.string → list Value.val → option (Machine.P code obj (Machine.res code obj))).
     Notation wpc := (wpP (Conforms.run known) named).
   ```
   `T` is the table of classes, `known` is what a call of the code runs, `named` is what a call of the JDK
   runs. A proof about one unit that calls nothing of the code holds for any of them, so they stay variables.
4. Check:
   ```bash
   sbt "project/Rocq/testOnly frflow.project.rocq.SepLogicSuite"
   ```

## 3. The claim

A claim has this form:

```coq
Lemma name t (parameters) :
  facts about the parameters →
  what the unit owns before -∗
  wpc t (Ir.exec T (Ir.initial this [] arguments unit)) ⊤
    (λ o, ⌜what the result o is⌝ ∗ what the unit owns after).
```

| Part | What to write |
|---|---|
| `t` | the thread; always a parameter |
| `Ir.initial this [] arguments unit` | `this` is `Some (vref cls r)` for a method of an object at `r`, `None` otherwise; `arguments` is the list of argument values; `unit` is the generated definition (`m_Account_deposit_3`) |
| facts | plain propositions, before `→`: ranges of numbers, what a field holds (`field fields "balance" = Some (vint n)`) |
| owned before | `r ↦obj (cls, fields)`: the object at `r`, whole. `r ↦obj{dq} (cls, fields)`: a share of it, enough to read |
| result | `o = Ok v` for a value returned; `o = Exc x` for an exception thrown |
| owned after | the same objects with their new fields. What is not given back is lost to the caller |

Rules for choosing them:

- **Give the unit ownership of every object it reads or writes.** A read needs any share. A write needs the
  whole object.
- **State number ranges.** An `Int` wraps: `a + b` is `wrap 32 (a + b)`. Either keep `wrap` in the claim or
  assume a range in which it is the identity.
- **Values.** `vint n` is an `Int`, `VBool b` a `Boolean`, `VUnit` unit, `vref cls r` an object of the code.

## 4. The proof cycle

A goal about a unit has the form `wpc t (Iter (Ir.turn T) c k) ⊤ Φ`, where `c` is the current configuration.
A proof repeats one cycle:

| Tactic | When | After it |
|---|---|---|
| `wpc_steps T known named` | the goal is at a configuration | takes the steps that run no operation, then one more step. The goal is at an operation, at the branch taken, or at `Ret o` |
| `wpc_op` | the goal is at an operation | the operation's program is unfolded. If it is pure (arithmetic, a comparison) the goal is at a configuration again. Otherwise it starts with a machine operation (`Vis …`) |
| `wpc_vis` then `iApply rule` | the goal starts with a machine operation | the rule asks for the ownership the operation needs (section 9) |
| `wpc_var` | after `wpc_op`, the goal shows `Meaning.held …` | the read of a local `var` becomes a field read |
| `wpc_skips T known named` | the next statement is a `While` | takes the steps that run no operation and stops at the head of the loop |
| `iApply wpP_ret` | the goal is `wpc t (Ret o) ⊤ Φ` | the goal is `Φ o` |

`wpc_steps` stops with an error when the next step needs a value Rocq cannot compute, most often an `If` on a
boolean that is not known. Then split the cases (`destruct`) or rewrite with a fact, and go on.

To see where a proof is, put `Show.` after any tactic. The configuration in the goal shows the statement
being evaluated (`c_focus`), the locals (`e_locals`) and the frames (`c_kont`).

## 5. Code that only computes

```scala
def larger(a: Int, b: Int): Int = if a > b then a else b
```
```coq
Definition m_Numbers_larger_34 : func :=
  Func ["a_1"; "b_2"]
    (Bind "test_3"
       (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "a_1") [] [(AVar "b_2")]))
     (If (AVar "test_3")
        (Return (AVar "a_1"))
        (Return (AVar "b_2")))).
```

The unit touches no object, so the claim has no ownership:

```coq
Lemma larger_is_max t (a b : Z) :
  ⊢ wpc t (Ir.exec T (Ir.initial None [] [vint a; vint b] m_Numbers_larger_34)) ⊤
      (λ o, ⌜o = Ok (vint (Z.max a b))⌝).
Proof.
  iStartProof. unfold Ir.exec.
  wpc_steps T known named. wpc_op.
  destruct (a >? b)%Z eqn:Hgt.
  - wpc_steps T known named. wpc_steps T known named. iApply wpP_ret. iPureIntro.
    apply Z.gtb_lt in Hgt. rewrite Z.max_l; [reflexivity | lia].
  - wpc_steps T known named. wpc_steps T known named. iApply wpP_ret. iPureIntro.
    rewrite Z.gtb_ltb in Hgt. apply Z.ltb_ge in Hgt. rewrite Z.max_r; [reflexivity | lia].
Qed.
```

| Line | What it does |
|---|---|
| `iStartProof. unfold Ir.exec.` | enters the logic; the goal shows the initial configuration |
| `wpc_steps … . wpc_op.` | steps to the comparison and unfolds it. It is pure: the goal is at `Cont (Ok (VBool (a >? b)))` |
| `destruct (a >? b)%Z eqn:Hgt.` | the next step is the `If`, and `a >? b` is not known: two cases |
| `wpc_steps … . wpc_steps … .` | the first binds `test_3` and takes the branch; the second evaluates the `Return` and ends the unit |
| `iApply wpP_ret. iPureIntro.` | the goal is the plain fact `Ok (vint a) = Ok (vint (Z.max a b))` |
| last line of each case | arithmetic |

A claim with no fact before it and no ownership starts with `⊢`, and its proof with `iStartProof`. One with a
fact starts with `intros H. iStartProof.`; one with ownership starts with `iIntros (H1 H2) "Hr"`.

## 6. A field read

```scala
def total: Int = balance
```
```coq
Definition m_Account_total_4 : func :=
  Func []
    (Op (PGetField (AVar "this") "balance")).
```

A read needs a share of the object, of any size, and gives it back:

```coq
Lemma total_reads t r cls fields dq (n : Z) :
  field fields "balance" = Some (vint n) → writer fields "balance" = None →
  r ↦obj{dq} (cls, fields) -∗
  wpc t (Ir.exec T (Ir.initial (Some (vref cls r)) [] [] m_Account_total_4)) ⊤
    (λ o, ⌜o = Ok (vint n)⌝ ∗ r ↦obj{dq} (cls, fields)).
Proof.
  iIntros (Hf Hw) "Hr". unfold Ir.exec.
  wpc_steps T known named. wpc_op.
  wpc_vis. iApply wp_obj_get. iModIntro. iExists dq, cls, fields, (vint n). iFrame "Hr".
  iSplit; [done |]. iIntros "!> Hr !>". cbn [pbind].
  wpc_steps T known named. iApply wpP_ret. by iFrame "Hr".
Qed.
```

The second fact, `writer fields "balance" = None`, says no thread is in the middle of writing the field
(section 7). The rule of a read requires it.

The two middle lines are the pattern for every machine operation:

| Tactic | What it does |
|---|---|
| `wpc_vis.` | separates the operation `ObjGet r "balance"` from what follows it |
| `iApply wp_obj_get.` | applies the rule of a field read. The goal becomes what the rule needs |
| `iModIntro.` | no shared invariant is opened |
| `iExists dq, cls, fields, (vint n).` | names the share, the class, the fields and the value that will be read |
| `iFrame "Hr".` | hands the ownership `Hr` to the rule |
| `iSplit; [done \|].` | the rule's side condition: the field holds that value and is not being written. `done` finds `Hf` and `Hw` |
| `iIntros "!> Hr !>".` | the read has happened; the ownership comes back as `Hr` |
| `cbn [pbind].` | passes the value read to the rest of the program |

## 7. A field write

```scala
def deposit(n: Int): Unit = if n > 0 then balance = balance + n
```

The proof is `deposit_adds` in `Deposit.v`. Three things differ from a read.

**The claim owns the object whole and returns it changed:**

```coq
Lemma deposit_adds t r cls fields (n k : Z) :
  (0 < k)%Z → field fields "balance" = Some (vint n) → writer fields "balance" = None →
  volatile T cls "balance" = false →
  r ↦obj (cls, fields) -∗
  wpc t (Ir.exec T (Ir.initial (Some (vref cls r)) [] [vint k] m_Account_deposit_3)) ⊤
    (λ o, ⌜o = Ok VUnit⌝ ∗
       r ↦obj (cls, written (with_field fields (writing "balance") (VTid t)) "balance" (vint (wrap 32 (n + k))))).
```

**A write of a field that is not volatile is two machine operations**: `ObjMark` records that thread `t` is
writing the field, then `ObjSet` stores the value and removes the mark. A read by another thread between the
two is a data race, and the rule of a read excludes it. The proof applies both rules:

```coq
wpc_steps T known named. wpc_op.
replace (volatile T cls "balance") with false by (symmetry; exact Hvol). cbn [pbind].
wpc_vis. iApply wp_obj_mark. iModIntro. iExists cls, fields. iFrame "Hr". iSplit; [done |].
iIntros "!> Hr !>". cbn [pbind].
wpc_vis. iApply wp_obj_set. iModIntro. iExists cls, _. iFrame "Hr".
iSplit; [iPureIntro; by rewrite /writer field_with_same |].
iIntros "!> Hr !>". cbn [pbind].
```

The fields in the postcondition, `written (with_field fields (writing "balance") (VTid t)) "balance" v`, are
exactly what the two operations leave: marked, then written with the mark removed.

**A branch decided by a fact, not by cases.** The claim assumes `0 < k`, so only one branch of the `if` runs.
Instead of `destruct`, rewrite the test:

```coq
wpc_steps T known named. wpc_op.
replace (k >? 0)%Z with true by (symmetry; apply Z.gtb_lt; exact Hk).
```

## 8. A loop

```scala
def countUp(n: Int): Int =
  var i = 0
  while i < n do i = i + 1
  i
```
```coq
Definition m_Numbers_countUp_35 : func :=
  Func ["n_1"]
    (Bind "i_2"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "_"
        (While
           (Bind "on_3"
              (Op (PGetVar (AVar "i_2")))
            (Op (PCallExtern (Member "scala.Int" "<" …) (AVar "on_3") [] [(AVar "n_1")])))
           (Bind "value_5"
              (Bind "on_4"
                 (Op (PGetVar (AVar "i_2")))
               (Op (PCallExtern (Member "scala.Int" "+" …) (AVar "on_4") [] [(AVal (vint (1)%Z))])))
            (Op (PSetVar (AVar "i_2") (AVar "value_5")))))
      (Op (PGetVar (AVar "i_2"))))).
```

A local `var` is an object with one field, `"value"`. `PNewVar` makes it, `PGetVar` reads it, `PSetVar`
writes it (mark, then set).

The claim assumes `n` in the range of a non-negative `Int`, so that `i + 1` does not wrap:

```coq
Lemma countUp_counts t (n : Z) :
  (0 <= n < 2147483648)%Z →
  ⊢ wpc t (Ir.exec T (Ir.initial None [] [vint n] m_Numbers_countUp_35)) ⊤
      (λ o, ⌜o = Ok (vint n)⌝).
```

A loop is proven with an invariant: what holds every time the run is at the head of the loop. Here: the
variable holds some `i` with `0 ≤ i ≤ n`. The proof has four parts.

**1. Reach the head of the loop.** `wp_obj_new` gives ownership of the new variable; `wpc_skips` stops at the
`While`.

```coq
intros Hn. iStartProof. unfold Ir.exec.
wpc_steps T known named. wpc_op.
wpc_vis. iApply wp_obj_new. iIntros "!>" (ri) "Hi". cbn [pbind].
wpc_skips T known named.
```

**2. State the invariant and start the induction.** `iAssert` replaces the fact "the variable holds 0" by the
invariant. `iLöb` adds the hypothesis `IH`: the goal itself, for every `i`, usable once a step has been
taken.

```coq
iAssert (∃ i : Z, ⌜(0 <= i <= n)%Z⌝ ∗ ri ↦obj ("<var>:scala.Int", [("value", vint i)]))%I
  with "[Hi]" as (i) "[%Hi Hi]".
{ iExists 0%Z. iFrame "Hi". iPureIntro. lia. }
iLöb as "IH" forall (i Hi).
```

**3. One turn.** Run the test `i < n` and split on it. In the case where it holds, run the body: read `i`,
add 1, write `i`. `wpc_skips` then brings the goal back to the head of the loop, and `IH` closes it for
`i + 1`. Each `…` below is the rest of the rule's pattern, as in sections 6 and 7; `Tutorial.v` has it in
full.

```coq
wpc_steps T known named.
wpc_steps T known named. wpc_op. wpc_var.
wpc_vis. iApply wp_obj_get. iModIntro. iExists _, _, _, (vint i). iFrame "Hi".
iSplit; [done |]. iIntros "!> Hi !>". cbn [pbind].
wpc_steps T known named. wpc_op.
destruct (i <? n)%Z eqn:Hlt.
- wpc_steps T known named.
  wpc_steps T known named. wpc_op. wpc_var.
  wpc_vis. iApply wp_obj_get. … cbn [pbind].
  wpc_steps T known named. wpc_op.
  apply Z.ltb_lt in Hlt. rewrite (wrap_small (i + 1)); [| lia].
  wpc_steps T known named. wpc_op.
  wpc_vis. iApply wp_obj_mark. … cbn [pbind].
  wpc_vis. iApply wp_obj_set. … cbn [pbind].
  wpc_skips T known named.
  iApply ("IH" $! (i + 1)%Z with "[%] Hi"). lia.
```

`IH` applies because the configuration at the head of a loop is the same at every turn: a frame restores the
locals of the place it was pushed at (CODE.md section 5, rule 3). Only what the variable holds differs, and
the invariant covers that.

**4. Leaving the loop.** In the other case `i < n` is false and `i ≤ n`, so `i = n`. The loop ends, `i` is
read and returned.

```coq
- apply Z.ltb_ge in Hlt. assert (i = n) as -> by lia.
  wpc_steps T known named.
  wpc_steps T known named. wpc_op. wpc_var.
  wpc_vis. iApply wp_obj_get. iModIntro. iExists _, _, _, (vint n). iFrame "Hi".
  iSplit; [done |]. iIntros "!> Hi !>". cbn [pbind].
  wpc_steps T known named. iApply wpP_ret. done.
```

## 9. Rules of the machine operations

Each rule is a lemma of `FrFlow/Sep/Rules.v`. The ones a unit that uses objects and variables needs:

| Operation | Rule | Needs | Gives |
|---|---|---|---|
| `ObjNew cls fields` | `wp_obj_new` | nothing | `r ↦obj (cls, fields)` for a new `r` |
| `ObjGet r name` | `wp_obj_get` | a share `r ↦obj{dq} (cls, fields)`; the field holds `v`; no thread is writing it | the share back; the result is `v` |
| `ObjMark r name` | `wp_obj_mark` | `r ↦obj (cls, fields)` whole; no thread is writing the field | the object with the field marked as written by `t` |
| `ObjSet r name v` | `wp_obj_set` | `r ↦obj (cls, fields)` whole; the field is marked by `t`, or by no thread | the object with the field holding `v` and no mark |

`Rules.v` has the rules of the other operations: objects from outside the code (locks, queues), threads
started and joined, monitors.

## 10. When a tactic fails

| Symptom | Cause | What to do |
|---|---|---|
| `wpc_steps`: "No matching clauses for match", at the first tactic | the goal is not in the logic yet | start with `iStartProof` or `iIntros` |
| `wpc_steps`: "No matching clauses for match", later | the next step needs a value that is not known: an `If` on an unknown boolean, or a result that is not known to be a value | `destruct` the value, or `replace` it using a fact |
| `wpc_steps` fails and the goal is `wpc t (pbind …) …` or `wpc t (Vis …) …` | the goal is at an operation, not at a configuration | `wpc_op`, or `wpc_vis` and the operation's rule |
| after `wpc_op` the goal shows `Meaning.held (VObj (Ref "<var>…" r))` | a local `var` is read | `wpc_var` |
| after `wpc_op` the goal shows a long `fix pbind` term | the operation is several machine operations in sequence | `wpc_vis`, the rule, then `cbn [pbind]` |
| `iSplit; [done \|]` fails after a rule | the rule's side condition does not follow from the facts in the context | add the missing fact to the claim (what the field holds, that it is not being written) |
| `iApply "IH"` fails | the goal is not back at the head of the loop, or the invariant is not re-established | `wpc_skips` first; check what the variable holds against the invariant |
| "Syntax error" at `rewrite … by …` | Iris loads another `rewrite` | write `rewrite L; [\| tactic]` |

## 11. What has no worked example yet

- **A call of another unit of the code.** `wpc_call` replaces the call by the callee's program, but the proof
  then needs the table of classes and `known` fixed to the generated units, which the sample file does not
  have.
- **Exceptions.** A postcondition can say `o = Exc x`; no proof here does.
- **Objects shared between threads.** That needs invariants (the mask argument `⊤` and the `iModIntro` step
  of each rule are where they would be opened).
- **A node of a model.** This logic is over runs of the machine, not over histories (CODE.md 14.2).
