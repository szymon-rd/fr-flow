# Proving what a method does: a tutorial

This tutorial teaches you to state, in Rocq, what a Scala method does, and to prove it. It goes through four
methods. Each one adds one idea to the previous:

1. `larger`: a method that only computes. You learn what a claim looks like and how a proof moves.
2. `total`: a method that reads a field. You learn what it means to own an object.
3. `deposit`: a method that writes a field. You learn why a write is two operations.
4. `countUp`: a method with a loop. You learn what a loop invariant is.

You need to read Scala. You do not need to know Rocq well: every tactic is explained where it first appears,
together with what Rocq shows on the screen before and after it.

Everything shown here is real. The proofs are in `modules/project/src/test/resources/rocq/Tutorial.v` and
`Deposit.v`, and the test `SepLogicSuite` checks them. What Rocq prints is copied from an actual run, with
long parts cut and marked `…`.

## The idea, before any Rocq

A test runs a method on the inputs you thought of. A proof covers all inputs. Here is how that is possible.

FrFlow turns a Scala method into a small program in a very simple language. Rocq has a function, `step`, that
runs such a program one step at a time. So Rocq can run the method.

Now run it with letters instead of numbers: call `larger(a, b)` where `a` and `b` are unknown integers. Most
steps do not care what `a` and `b` are: binding a variable, pushing a value around. Rocq does those by itself.
A few steps do care: an `if` has to know which way to go. There you tell Rocq to consider both ways. When
each run ends, you look at the result and check it is what you claimed.

That is the whole method of proof in this tutorial: run the program with unknown inputs, help where the run
depends on them, check the result at the end.

## Chapter 1. A method that only computes

### The method

```scala
def larger(a: Int, b: Int): Int = if a > b then a else b
```

### What FrFlow makes of it

FrFlow reads the compiled method and writes this definition. It is the method as a *function* in a small
language of statements (the form is known as A-normal form):

```coq
Definition m_Numbers_larger_34 : func :=
  Func ["a_1"; "b_2"]
    (Bind "test_3"
       (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "a_1") [] [(AVar "b_2")]))
     (If (AVar "test_3")
        (Return (AVar "a_1"))
        (Return (AVar "b_2")))).
```

Read it from the top:

- `Func ["a_1"; "b_2"] …` The method has two parameters. FrFlow renamed `a` and `b` to `a_1` and `b_2` so
  that every name in a function is different from every other.
- `Bind "test_3" (…) (…)` Do the first thing in parentheses, call its result `test_3`, then do the second
  thing.
- `Op (PCallExtern … ">" … (AVar "a_1") … [(AVar "b_2")])` The first thing: call `>` of `scala.Int` on `a_1`
  with the argument `b_2`. `Op` means "one operation". `PCallExtern` means the operation is a call of
  something that is not part of the code being verified, here Scala's own `Int.>`.
- `If (AVar "test_3") (…) (…)` The second thing: if `test_3` is true do the first branch, else the second.
- `Return (AVar "a_1")` The result is the value of `a_1`.

The Scala `if a > b` became two lines: first compute `a > b` and give it a name, then branch on the name.
That is the only change. A function always names a result before using it.

### Saying what we want

In words: *for any two integers `a` and `b`, calling `larger` with them gives the larger of the two.*

In Rocq this is built from three pieces, one inside the other.

**The innermost piece is the call.**

```coq
Anf.initial None [] [vint a; vint b] m_Numbers_larger_34
```

This is the state of the program at the moment the method is called. `Anf.initial` takes four things:

- `None`: the object the method is called on. `larger` never uses `this`, so we give none.
- `[]`: variables captured from an enclosing method. Only lambdas have those. Empty here.
- `[vint a; vint b]`: the arguments. `vint a` is the integer `a` as a value of the program. (Rocq sometimes
  prints it as `VObj (Int a)`. It is the same thing.)
- `m_Numbers_larger_34`: the function to run.

**Around it: run to the end.**

```coq
Anf.exec T (Anf.initial None [] [vint a; vint b] m_Numbers_larger_34)
```

`Anf.exec` means: keep taking steps from this state until the function finishes. `T` stands for the classes of the
program; `larger` does not use any, so `T` plays no part here.

**Around that: what we claim about the run.**

```coq
wpc t (Anf.exec T (…)) ⊤ (λ o, ⌜o = Ok (vint (Z.max a b))⌝)
```

Read `wpc t program ⊤ (λ o, …)` as: *when thread `t` runs this program, nothing goes wrong, and if it finishes
with outcome `o`, then `…` is true of `o`.*

- `t` is the thread that runs the method. It can be any thread, so it is a parameter of the lemma.
- `⊤` has to do with data shared between threads. Nothing is shared in this tutorial; always write `⊤`.
- `o` is the outcome. `Ok v` means the method returned the value `v`. (The other possibility is `Exc x`: it
  threw an exception.)
- `⌜ … ⌝` wraps an ordinary mathematical statement.

Put together:

```coq
Lemma larger_is_max t (a b : Z) :
  ⊢ wpc t (Anf.exec T (Anf.initial None [] [vint a; vint b] m_Numbers_larger_34)) ⊤
      (λ o, ⌜o = Ok (vint (Z.max a b))⌝).
```

`Z` is Rocq's type of integers. The `⊢` at the front says the claim needs nothing to start from. The next
chapter has a claim that does need something.

### The proof, one tactic at a time

A Rocq proof is a list of commands, called tactics. At every moment Rocq shows a *goal*: what is left to
prove. Each tactic changes the goal. The proof is done when nothing is left.

**Start.**

```coq
iStartProof. unfold Anf.exec.
```

`iStartProof` switches to the notation used in this kind of proof. `unfold Anf.exec` opens the definition of
"run to the end". Rocq now shows:

```
wpc t
  (Iter (Anf.turn T)
     (Anf.initial None [] [vint a; vint b] m_Numbers_larger_34)
     (λ o, Ret o))
  ⊤ (λ o, ⌜o = Ok (vint (a `max` b))⌝)
```

This is `wpc` with its four parts, in the order they were given in the lemma:

- `t`, the thread;
- the program still to run, in the first pair of parentheses;
- `⊤`;
- the claim about the outcome, `(λ o, ⌜o = Ok (vint (a `max` b))⌝)`. (`a `max` b` is how Rocq prints
  `Z.max a b`.)

Every goal in this chapter has these four parts. The first, third and fourth never change. Only the program
changes: each tactic replaces it by what is left to run. The claim about the outcome waits, untouched, until
the program has finished.

Here the program is `Iter (Anf.turn T) state …`, which is how "keep taking steps from `state`" is written. To
know where a proof is, look at the state.

**Run until something has to be done.**

```coq
wpc_steps T known named.
```

This tactic runs the program forward as far as it can without help. It stops at the first operation. (`T`,
`known` and `named` are the same three words every time; they are explained in the last chapter.) Rocq shows:

```
wpc t
  (pbind
     (Prims.call_extern T (Member "scala.Int" ">" …) (VObj (Int a)) [] [VObj (Int b)])
     (λ o,
        Iter (Anf.turn T)
          {| Anf.c_env := {| … Anf.e_locals := [("b_2", VObj (Int b)); ("a_1", VObj (Int a))]; … |};
             Anf.c_focus := Anf.Cont o;
             Anf.c_kont := [Anf.FBind … "test_3" (Anf.If (Anf.AVar "test_3") …)] |}
          …))
  ⊤ (λ o, ⌜o = Ok (vint (a `max` b))⌝)
```

The last line is the same as before. The program has changed. It now has two parts, joined by `pbind` ("do
the first, then the second with its result"):

- The first part is the operation the program has reached: the call of `>` on `a` and `b`.
- The second part, `(λ o, Iter …)`, says what happens with the operation's result `o`: keep stepping from a
  new state.

Two different things are called `o` on this screen. The `o` in `(λ o, Iter …)` is the result of the
comparison. The `o` in the last line is the outcome of the whole method. They are unrelated; Rocq reuses the
letter.

This is the first time a state is written out, so here is how to read one. It is called a *configuration* and
has three fields:

- `c_env` holds the local variables: `e_locals` says `b_2` is `b` and `a_1` is `a`.
- `c_focus` says what the program is doing right now. `Cont o` means "a result `o` has just arrived".
- `c_kont` is a list of things still to do. Its one entry, `FBind … "test_3" (If …)`, says: "when a result
  arrives, call it `test_3` and continue with the `If`".

So the comparison's result is put in the focus, and the entry next to it says what will be done with it. The
next step of the program will do exactly that: take the result out of the focus and add it to the locals
under the name `test_3`.

**Do the operation.**

```coq
wpc_op.
```

The operation is a comparison of two integers. Rocq knows what that gives. The goal becomes:

```
wpc t
  (Iter (Anf.turn T)
     {| Anf.c_env := {| … Anf.e_locals := [("b_2", VObj (Int b)); ("a_1", VObj (Int a))]; … |};
        Anf.c_focus := Anf.Cont (Ok (VBool (a >? b)%Z));
        Anf.c_kont := [Anf.FBind … "test_3" (Anf.If (Anf.AVar "test_3") …)] |}
     …)
  ⊤ (λ o, ⌜o = Ok (vint (a `max` b))⌝)
```

The goal is back to the one-part shape. The focus says: the result `VBool (a >? b)` has arrived. `a >? b` is
Rocq's notation for the boolean "is `a` greater than `b`".

**The run now depends on `a` and `b`.**

The next step would name the result `test_3` and take the `If`. But which branch? That depends on whether
`a >? b` is true, and Rocq does not know. If you call `wpc_steps` here it fails. You have to split:

```coq
destruct (a >? b)%Z eqn:Hgt.
```

This makes two goals: one where `a >? b` is `true`, one where it is `false`. In each, the fact is recorded
under the name `Hgt` for later use. The proof continues separately in each case. A `-` in front of a line
starts a case.

**First case: `a >? b` is true.**

```coq
- wpc_steps T known named.
```

The program runs until the branch is taken. Rocq shows:

```
wpc t
  (Iter (Anf.turn T)
     {| Anf.c_env := {| … Anf.e_locals := [("test_3", VBool true); ("b_2", …); ("a_1", …)]; … |};
        Anf.c_focus := Anf.Eval (Anf.Return (Anf.AVar "a_1"));
        Anf.c_kont := [] |}
     …)
  ⊤ (λ o, ⌜o = Ok (vint (a `max` b))⌝)
```

`test_3` is now a local variable holding `true`. The focus is `Eval (Return (AVar "a_1"))`: the program is
about to evaluate the first branch. Nothing is left in `c_kont`.

```coq
  wpc_steps T known named.
```

The program runs to its end:

```
wpc t (Ret (Ok (VObj (Int a)))) ⊤ (λ o, ⌜o = Ok (vint (a `max` b))⌝)
```

`Ret (Ok (VObj (Int a)))` is a program that does nothing but give the outcome `Ok a`. The method has
returned `a`. Now, for the first time, the claim about the outcome is used.

```coq
  iApply wpP_ret. iPureIntro.
```

`wpP_ret` is the rule for a finished program: it puts the program's outcome in place of `o` in the claim.
`iPureIntro` removes the `⌜ ⌝` wrapping. What is left is plain mathematics:

```
Ok (VObj (Int a)) = Ok (vint (a `max` b))
```

In words: `a` is the maximum of `a` and `b`. That is true because we are in the case where `a >? b`.

```coq
  apply Z.gtb_lt in Hgt. rewrite Z.max_l; [reflexivity | lia].
```

The first tactic turns the recorded fact `(a >? b) = true` into `b < a`. The second uses the library fact
that `max a b = a` when `b ≤ a`; `lia` is Rocq's solver for such inequalities.

**Second case: `a >? b` is false.** The same tactics, and the program reaches `Return (AVar "b_2")`.

### The whole proof

```coq
Proof.
  iStartProof. unfold Anf.exec.
  wpc_steps T known named. wpc_op.
  destruct (a >? b)%Z eqn:Hgt.
  - wpc_steps T known named. wpc_steps T known named. iApply wpP_ret. iPureIntro.
    apply Z.gtb_lt in Hgt. rewrite Z.max_l; [reflexivity | lia].
  - wpc_steps T known named. wpc_steps T known named. iApply wpP_ret. iPureIntro.
    rewrite Z.gtb_ltb in Hgt. apply Z.ltb_ge in Hgt. rewrite Z.max_r; [reflexivity | lia].
Qed.
```

### What to keep from this chapter

- `wpc_steps` runs the program until it reaches an operation, a branch, or the end.
- `wpc_op` carries out an operation that is a pure computation.
- When the program must choose and the choice depends on an unknown, you split the cases.
- At the end, `iApply wpP_ret` and `iPureIntro` leave ordinary mathematics.
- To see where you are, look at `c_focus` in the goal. You can put `Show.` after any tactic to print the goal.

## Chapter 2. A method that reads a field

### The method

```scala
final class Account(opening: Int):
  private var balance: Int = opening
  def total: Int = balance
```

```coq
Definition m_Account_total_4 : func :=
  Func []
    (Op (PGetField (AVar "this") "balance")).
```

One operation: read the field `balance` of `this`.

### The new problem

`larger` depended only on its arguments. `total` depends on an object, and an object can be changed by other
threads while this one runs. So the sentence "`total` returns the balance" is not precise enough. Which
balance, if another thread is depositing at the same moment?

The logic used here answers with *ownership*. A proof can hold an object. While it holds the object, no other
thread can change it, so the proof can rely on what the fields contain. Ownership is written

```coq
r ↦obj (cls, fields)
```

and read: *I hold the object at address `r`; its class is `cls` and its fields are `fields`.* Here `r` is a
number (where the object is in memory), `cls` is the class name, and `fields` is a list of field names with
their values.

Reading does not need the whole object. Ownership can be cut into shares; a thread holding any share can
read, and no one can write while shares are out. A share is written `r ↦obj{dq} (cls, fields)`, where `dq`
says how large the share is. For reading, any size will do, so `dq` is a parameter.

### The claim

In words: *if the account at `r` has balance `n`, and I hold a share of it, then `total` returns `n` and I
still hold the share afterwards.*

```coq
Lemma total_reads t r cls fields dq (n : Z) :
  field fields "balance" = Some (vint n) → writer fields "balance" = None →
  r ↦obj{dq} (cls, fields) -∗
  wpc t (Anf.exec T (Anf.initial (Some (vref cls r)) [] [] m_Account_total_4)) ⊤
    (λ o, ⌜o = Ok (vint n)⌝ ∗ r ↦obj{dq} (cls, fields)).
```

Line by line:

- First line of the statement: two facts the claim assumes, each followed by `→`.
  - `field fields "balance" = Some (vint n)`: among the fields, `balance` holds the integer `n`.
  - `writer fields "balance" = None`: no thread is in the middle of writing `balance`. The next chapter
    explains what "in the middle of writing" means. For now: it is a condition for a read to be safe.
- Second line: `r ↦obj{dq} (cls, fields) -∗`. The share we start with. `-∗` reads "given this, …".
- Third line: the call. This time the method does use `this`, so the first argument of `Anf.initial` is
  `Some (vref cls r)`: "the object of class `cls` at address `r`". There are no arguments, hence the last
  `[]`.
- Fourth line: what holds at the end. `∗` reads "and also holding". The result is `n`, and we hold the share
  again.

Giving the share back matters. A caller that proved something using `total_reads` gets its share back and
can go on using the object.

### The proof

```coq
iIntros (Hf Hw) "Hr". unfold Anf.exec.
```

`iIntros` gives names to what the claim assumes: `Hf` and `Hw` for the two facts, `"Hr"` for the share. Rocq
shows:

```
"Hr" : r ↦obj{dq} (cls, fields)
--------------------------------------∗
wpc t (Iter (Anf.turn T) (Anf.initial (Some (vref cls r)) [] [] m_Account_total_4) …)
  ⊤ (λ o, ⌜o = Ok (vint n)⌝ ∗ r ↦obj{dq} (cls, fields))
```

Above the line is what we hold. Below is what we must prove.

```coq
wpc_steps T known named. wpc_op.
```

As before: run to the first operation and open it. But this time the operation is not a computation:

```
wpc t
  (Vis (ObjGet r "balance")
     (λ x, … Iter (Anf.turn T) {| … Anf.c_focus := Anf.Cont o; Anf.c_kont := [] |} …))
  ⊤ (λ o, ⌜o = Ok (vint n)⌝ ∗ r ↦obj{dq} (cls, fields))
```

`Vis (ObjGet r "balance") …` is an operation on memory: read field `balance` of the object at `r`. Rocq
cannot compute its result, because the result depends on what is in memory. This is where ownership is used.
Every memory operation has a *rule* that says what you must hold to perform it and what you get back.

```coq
wpc_vis. iApply wp_obj_get.
```

`wpc_vis` separates "this one operation" from "the rest of the program". `wp_obj_get` is the rule for a field
read. After applying it, Rocq shows what the rule asks:

```
"Hr" : r ↦obj{dq} (cls, fields)
--------------------------------------∗
|={⊤,?}=>
  ∃ dq0 cls0 fields0 v,
    r ↦obj{dq0} (cls0, fields0) ∗
    ⌜field fields0 "balance" = Some v ∧ writer fields0 "balance" = None⌝ ∗
    ▷ (r ↦obj{dq0} (cls0, fields0) ={?,⊤}=∗ wpc t (… continue with v …) ⊤ (… the same claim …))
```

It asks three things, joined by `∗`:

1. A share of the object at `r`, of some size `dq0`, with some class and fields.
2. That in those fields `balance` holds some value `v` and is not being written.
3. That, once the read is done and the share is handed back, the rest of the program is fine with `v` as the
   value read.

The next tactics answer these in order.

```coq
iModIntro. iExists dq, cls, fields, (vint n). iFrame "Hr".
```

- `iModIntro` deals with the `|={⊤,?}=>` at the front. That symbol is where data shared between threads
  would be unlocked. We unlock nothing.
- `iExists dq, cls, fields, (vint n)` fills in the four unknowns after `∃`: our share, our class, our fields,
  and the value we expect to read.
- `iFrame "Hr"` hands over the share. That answers the first request.

```coq
iSplit; [done |].
```

This answers the second request. `done` finds the two facts `Hf` and `Hw`, which say exactly what is asked.

```coq
iIntros "!> Hr !>". cbn [pbind].
```

This starts the third request. The read has now happened. `"Hr"` in the middle takes the share back under the
same name. `cbn [pbind]` passes the value read to the rest of the program. Rocq shows:

```
"Hr" : r ↦obj{dq} (cls, fields)
--------------------------------------∗
wpc t (Iter (Anf.turn T) {| … Anf.c_focus := Anf.Cont (Ok (vint n)); Anf.c_kont := [] |} …)
  ⊤ (λ o, ⌜o = Ok (vint n)⌝ ∗ r ↦obj{dq} (cls, fields))
```

We hold the share again, and the program has the result `n`.

```coq
wpc_steps T known named. iApply wpP_ret. by iFrame "Hr".
```

Run to the end and finish. The claim at the end asks for two things, the result and the share; `iFrame "Hr"`
supplies the share and `by` closes what is left.

### What to keep from this chapter

- A method that touches an object needs ownership of it in its claim, and gives it back at the end.
- A memory operation is not computed. You apply its rule, and the rule asks for ownership and facts.
- The seven tactics from `wpc_vis` to `cbn [pbind]` are the same for every memory operation. Only the rule's
  name and what you put after `iExists` change. The following chapters show them without repeating the
  explanation.

## Chapter 3. A method that writes a field

### The method

```scala
def deposit(n: Int): Unit = if n > 0 then balance = balance + n
```

```coq
Definition m_Account_deposit_3 : func :=
  Func ["n_1"]
    (Bind "test_2"
       (Op (PCallExtern (Member "scala.Int" ">" …) (AVar "n_1") [] [(AVal (vint (0)%Z))]))
     (If (AVar "test_2")
        (Bind "value_4"
           (Bind "on_3"
              (Op (PGetField (AVar "this") "balance"))
            (Op (PCallExtern (Member "scala.Int" "+" …) (AVar "on_3") [] [(AVar "n_1")])))
         (Op (PSetField (AVar "this") "balance" (AVar "value_4"))))
        (Return (AVal VUnit)))).
```

Compare, branch, read `balance`, add, write `balance`. Only the last operation is new.

### Why a write is two operations

On the JVM, if one thread writes a plain field while another reads it, with nothing synchronising them, the
program has a *data race* and the reader may see anything. A proof must not succeed for such a program.

The model makes a race visible by splitting a write in two:

1. `ObjMark`: the thread puts a mark on the field: "I am writing this".
2. `ObjSet`: the thread stores the value and removes the mark.

Another thread could run between the two. If it reads the field then, it reads a marked field. The rule for a
read forbids that: it asks that the field is not being written. That was the fact
`writer fields "balance" = None` in the previous chapter. So a proof can only go through if no read can land
between the mark and the store, which is to say if there is no race.

To mark or to store, a thread must hold the whole object, not a share.

### The claim

In words: *if the account has balance `n`, the amount `k` is positive, and I hold the whole account, then
`deposit(k)` returns and the balance is `n + k`.*

```coq
Lemma deposit_adds t r cls fields (n k : Z) :
  (0 < k)%Z → field fields "balance" = Some (vint n) → writer fields "balance" = None →
  volatile T cls "balance" = false →
  r ↦obj (cls, fields) -∗
  wpc t (Anf.exec T (Anf.initial (Some (vref cls r)) [] [vint k] m_Account_deposit_3)) ⊤
    (λ o, ⌜o = Ok VUnit⌝ ∗
       r ↦obj (cls, written (with_field fields (writing "balance") (VTid t)) "balance" (vint (wrap 32 (n + k))))).
```

What is new compared with `total_reads`:

- `(0 < k)%Z`: the claim is only about positive amounts.
- `volatile T cls "balance" = false`: the field is not declared `@volatile`. A volatile field is written in
  one operation, a plain one in two; the function asks the class table `T` which it is. This claim is about the
  plain case.
- `r ↦obj (cls, fields)` without `{dq}`: the whole object.
- `Ok VUnit`: the method returns unit.
- The fields at the end are written as a formula. Read it from the inside out: take `fields`; put thread
  `t`'s mark on `balance` (`with_field … (writing "balance") (VTid t)`); then store the new value and remove
  the mark (`written … "balance" …`). It is exactly what the two operations do.
- `wrap 32 (n + k)`: an `Int` has 32 bits, so the sum is folded into that range, as on the JVM.

### The proof

The first part runs the comparison. The claim assumes `0 < k`, so only one branch can be taken. Instead of
splitting the cases, replace the test by `true`:

```coq
iIntros (Hk Hf Hw Hvol) "Hr". unfold Anf.exec.
wpc_steps T known named. wpc_op.
replace (k >? 0)%Z with true by (symmetry; apply Z.gtb_lt; exact Hk).
```

Then the read of `balance`, exactly as in Chapter 2, and the addition, which is a pure operation:

```coq
wpc_steps T known named. wpc_steps T known named. wpc_op.
wpc_vis. iApply wp_obj_get. iModIntro. iExists _, cls, fields, (vint n). iFrame "Hr".
iSplit; [done |]. iIntros "!> Hr !>". cbn [pbind].
wpc_steps T known named. wpc_op.
```

Then the write. `wpc_op` opens it; the `replace` tells Rocq the field is not volatile, which leaves the two
operations. Each gets its rule, with the same seven tactics as a read:

```coq
wpc_steps T known named. wpc_op.
replace (volatile T cls "balance") with false by (symmetry; exact Hvol). cbn [pbind].
wpc_vis. iApply wp_obj_mark. iModIntro. iExists cls, fields. iFrame "Hr". iSplit; [done |].
iIntros "!> Hr !>". cbn [pbind].
wpc_vis. iApply wp_obj_set. iModIntro. iExists cls, _. iFrame "Hr".
iSplit; [iPureIntro; by rewrite /writer field_with_same |].
iIntros "!> Hr !>". cbn [pbind].
```

The rule for the mark asks that no one is writing the field (`done` uses `Hw`). The rule for the store asks
that the mark on the field is ours; the tactic in brackets shows that from the fact that we just put it
there.

Finally the end:

```coq
wpc_steps T known named. iApply wpP_ret. by iFrame "Hr".
```

After the two rules, `"Hr"` is ownership of the object with the fields of the claim's last line, so
`iFrame "Hr"` closes the proof.

## Chapter 4. A method with a loop

### The method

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

Two things are new.

**A local `var` is an object.** A `var` can be changed, and a lambda could capture it, so it is kept in
memory like a field: a small object with one field named `"value"`. `PNewVar` creates it, `PGetVar` reads it,
`PSetVar` writes it. The name `i_2` holds the address of that object, not the number.

**`While test body`.** Run `test`; if it gives true, run `body` and start again; if false, stop.

### The new problem

In the earlier proofs we ran the program from start to end. Here the number of turns of the loop depends on
`n`, which is unknown. We cannot run "`n` turns".

The answer is a *loop invariant*: a statement that is true every time the program is at the top of the loop.
For `countUp`: *the variable holds some number `i` with `0 ≤ i ≤ n`.* With an invariant, the proof has three
obligations, none of which needs to know how many turns there are:

1. The invariant is true the first time the program reaches the loop.
2. If it is true at the top of the loop and the test succeeds, then after one run of the body it is true
   again.
3. If it is true at the top of the loop and the test fails, then the rest of the method gives what we
   claimed.

### The claim

In words: *for `n` between 0 and the largest `Int`, `countUp(n)` returns `n`.*

```coq
Lemma countUp_counts t (n : Z) :
  (0 <= n < 2147483648)%Z →
  ⊢ wpc t (Anf.exec T (Anf.initial None [] [vint n] m_Numbers_countUp_35)) ⊤
      (λ o, ⌜o = Ok (vint n)⌝).
```

The range is there because of `i + 1`. In the model, as on the JVM, that is `wrap 32 (i + 1)`. Inside the
range `0 ≤ z < 2147483648` wrapping changes nothing (`wrap_small` in `Tutorial.v`), and the invariant keeps
`i + 1` inside it.

The claim mentions no ownership: the method creates its variable itself.

### The proof

**Up to the loop.**

```coq
intros Hn. iStartProof. unfold Anf.exec.
wpc_steps T known named. wpc_op.
wpc_vis. iApply wp_obj_new. iIntros "!>" (ri) "Hi". cbn [pbind].
wpc_skips T known named.
```

The first operation is `PNewVar`. Its rule, `wp_obj_new`, asks nothing and gives ownership of the new object.
We call its address `ri` and the ownership `"Hi"`:

```
"Hi" : ri ↦obj ("<var>:scala.Int", [("value", VObj (Int 0))])
```

`wpc_skips` is a variant of `wpc_steps` that stops as soon as it would have to do something. Here it stops
with the `While` in focus, which is where the invariant has to be stated.

**Obligation 1: the invariant holds at first.**

```coq
iAssert (∃ i : Z, ⌜(0 <= i <= n)%Z⌝ ∗ ri ↦obj ("<var>:scala.Int", [("value", vint i)]))%I
  with "[Hi]" as (i) "[%Hi Hi]".
{ iExists 0%Z. iFrame "Hi". iPureIntro. lia. }
```

`iAssert` states the invariant: there is an `i` with `0 ≤ i ≤ n`, and we hold the variable containing `i`.
The line in braces proves it holds now, with `i = 0`. From here on, we know only what the invariant says: the
variable holds *some* `i` in range. That `i` was 0 is forgotten, on purpose.

**Setting up the induction.**

```coq
iLöb as "IH" forall (i Hi).
```

This adds a hypothesis named `"IH"`. It says: *from the top of the loop, with the invariant true for any
`i`, the rest of the run satisfies the claim.* That is the very thing we are proving. Rocq allows us to
assume it on one condition: it can only be used after the program has taken at least one step. This is
induction for loops. It is how obligation 2 will be closed: after one turn we will be back at the top of the
loop with the invariant true, and `"IH"` takes care of everything from there.

**The test.**

```coq
wpc_steps T known named.
wpc_steps T known named. wpc_op. wpc_var.
wpc_vis. iApply wp_obj_get. iModIntro. iExists _, _, _, (vint i). iFrame "Hi".
iSplit; [done |]. iIntros "!> Hi !>". cbn [pbind].
wpc_steps T known named. wpc_op.
destruct (i <? n)%Z eqn:Hlt.
```

Enter the loop, read `i`, compare with `n`. The read of a variable needs one extra tactic, `wpc_var`, which
turns "read the variable" into "read field `value` of its object"; after that it is the field read of
Chapter 2. The result of the test depends on `i` and `n`, so we split.

**Obligation 2: the test succeeded.**

```coq
- wpc_steps T known named.
  wpc_steps T known named. wpc_op. wpc_var.
  wpc_vis. iApply wp_obj_get. iModIntro. iExists _, _, _, (vint i). iFrame "Hi".
  iSplit; [done |]. iIntros "!> Hi !>". cbn [pbind].
  wpc_steps T known named. wpc_op.
  apply Z.ltb_lt in Hlt. rewrite (wrap_small (i + 1)); [| lia].
  wpc_steps T known named. wpc_op.
  wpc_vis. iApply wp_obj_mark. iModIntro. iExists _, _. iFrame "Hi". iSplit; [done |].
  iIntros "!> Hi !>". cbn [pbind].
  wpc_vis. iApply wp_obj_set. iModIntro. iExists _, _. iFrame "Hi". iSplit; [done |].
  iIntros "!> Hi !>". cbn [pbind].
  wpc_skips T known named.
  iApply ("IH" $! (i + 1)%Z with "[%] Hi"). lia.
```

This is the body: read `i`, add 1, write `i` (mark, then store, as in Chapter 3). The line with `wrap_small`
replaces `wrap 32 (i + 1)` by `i + 1`, which is allowed because `i < n` keeps it in range.

After the write, `wpc_skips` runs on and stops at the `While` again. The last line uses `"IH"` with `i + 1`
in place of `i`. It hands over the variable, which now contains `i + 1`, and `lia` shows `0 ≤ i + 1 ≤ n`.

`"IH"` applies because the goal is the same as when we stated it, except for the number in the variable. The
configuration at the top of a loop is identical at every turn: the same locals, the same things left to do.

**Obligation 3: the test failed.**

```coq
- apply Z.ltb_ge in Hlt. assert (i = n) as -> by lia.
  wpc_steps T known named.
  wpc_steps T known named. wpc_op. wpc_var.
  wpc_vis. iApply wp_obj_get. iModIntro. iExists _, _, _, (vint n). iFrame "Hi".
  iSplit; [done |]. iIntros "!> Hi !>". cbn [pbind].
  wpc_steps T known named. iApply wpP_ret. done.
```

The test says `i < n` is false; the invariant says `i ≤ n`; so `i = n`, and the first line replaces `i` by
`n` everywhere. The program leaves the loop, reads the variable, and returns what it read, which is `n`.

## Chapter 5. When you are stuck

Put `Show.` after the last tactic that worked and look at the goal.

**`wpc_steps` says "No matching clauses for match".** It could not run the program forward. Look at the goal:

- If the goal does not start with `wpc` under a line of dashes, the proof has not been started. Begin with
  `iStartProof`, or `iIntros` if the claim assumes something.
- If the focus is `Cont (Ok (VBool …))` with an expression inside that is not `true` or `false`, the program
  is about to branch on something unknown. Split it with `destruct`, or `replace` it using a fact you have.
- If the goal starts with `pbind` or `Vis` instead of `Iter`, the program is at an operation. Use `wpc_op`,
  or `wpc_vis` and the operation's rule.

**After `wpc_op` the goal mentions `Meaning.held`.** The program is reading a local `var`. Use `wpc_var`.

**After `wpc_op` the goal contains a long expression starting with `fix pbind`.** The operation consists of
several memory operations in a row (a write, for example). This is normal. Use `wpc_vis` and the rule for the
first one; `cbn [pbind]` afterwards tidies it up.

**`iSplit; [done |]` fails after a rule.** The rule asks for a fact you do not have. Read what it asks (it
is the part between `⌜ ⌝`) and add that fact to your claim's assumptions. The usual ones are what a field
holds and that it is not being written.

**`iApply "IH"` fails.** Either the program is not back at the top of the loop (use `wpc_skips` first), or
what you hold does not match the invariant (compare `"Hi"` in the goal with what you wrote in `iAssert`).

**"Syntax error" at `rewrite … by …`.** This form of `rewrite` is not available in these files. Write
`rewrite lemma; [| tactic]` instead.

## Chapter 6. Doing it for your own method

**Install Iris once.** The logic is built on the Iris library:

```bash
bin/setup-iris.sh
```

**Get the function of your method.** Add the method to one of the classes in
`modules/project/src/test/scala/frflow/project/rocq/samples/`, then regenerate the file of functions:

```bash
FRFLOW_ROCQ_WRITE=1 sbt "project/testOnly frflow.project.rocq.AnfSuite"
```

Your function is now in `modules/project/src/test/resources/rocq/Samples.v`. Search for the method's name; the
definition is called `m_<Class>_<method>_<number>`.

**Write the lemma** in `modules/project/src/test/resources/rocq/Tutorial.v`, inside the section that is
already there. The section begins with this, which you do not need to change:

```coq
Section tutorial.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list Value.val → option (Machine.P code obj (Machine.res code obj))).
  Notation wpc := (wpP (Conforms.run known) named).
```

These lines introduce the three names that appear in every tactic. They stand for the rest of the program:
`T` is the table of its classes, `known` is what runs when a method of the code is called, `named` is what
runs when certain JDK methods are called. The methods in this tutorial call none of those, so their proofs
hold whatever the three are, and they stay unknowns.

**Check it:**

```bash
sbt "project/Rocq/testOnly frflow.project.rocq.SepLogicSuite"
```

**Write the claim** by answering four questions:

1. What are the inputs? They become the lemma's parameters and the argument list of `Anf.initial`.
2. Which objects does the method read or write? For each, the claim needs ownership before `-∗` and gives it
   back at the end: a share if the method only reads, the whole object if it writes.
3. What must be true of the inputs and the fields for the claim to hold? Those are the facts before `→`.
   Include the range of any number that is added to or multiplied.
4. What is the result, and what do the objects contain afterwards? That is the last line.

## What this tutorial leaves out

- **A method that calls another method of the code.** The logic has a rule for it (`wpc_call`), but using it
  needs `T` and `known` to be the actual classes and functions, and the sample file does not provide them yet.
- **A method that throws.** A claim can say `o = Exc x`; no example here does.
- **An object used by several threads at once.** That needs a way to share ownership, which is what the `⊤`
  and the `iModIntro` in each rule are for.
- **Proving a node of a FrFlow model.** Those proofs use a different logic, about the history of events of a
  run rather than about ownership. See [EXECUTIONS.md](EXECUTIONS.md) and [CODE.md](CODE.md) section 14.2.

## The tactics, in one place

| Tactic | What it does |
|---|---|
| `iStartProof` / `iIntros (H…) "Hr"` | starts the proof; the second form names the assumed facts and the ownership |
| `wpc_steps T known named` | runs the program to the next operation, branch, or the end |
| `wpc_skips T known named` | runs the program but stops before doing anything; used to stop at a `While` |
| `wpc_op` | opens an operation; if it is a computation, carries it out |
| `wpc_var` | after `wpc_op`, turns the read of a local `var` into a field read |
| `wpc_vis` then `iApply rule` | applies the rule of a memory operation |
| `iModIntro. iExists …. iFrame "Hr". iSplit; [done \|]. iIntros "!> Hr !>". cbn [pbind].` | answers what the rule asks, and takes the ownership back |
| `destruct b eqn:H` | splits into the cases `b = true` and `b = false` |
| `iAssert (…)%I with "[Hi]" as (i) "[%Hi Hi]"` | states a loop invariant |
| `iLöb as "IH" forall (i Hi)` | starts the induction for a loop |
| `iApply wpP_ret` | finishes when the program has ended |

The rules of the memory operations used here are `wp_obj_new` (create an object), `wp_obj_get` (read a
field), `wp_obj_mark` and `wp_obj_set` (the two halves of a write). They are in `FrFlow/Sep/Rules.v`, with the
rules for threads and for objects of the JDK.
