# Scala compiled into the model: structures and `FrSpec`

The code at the bottom of the refinement graph is given in one of three ways: plain Scala that is tested
(`defineTested`), code written with the DSL that is proven (`define`, `program`), and a class of plain Scala that
is proven (`lifted[Class]`). This document is about the third: a class implementing a trait, compiled into FrFlow's
term language as the model is built. Rocq is printed from the terms and the evaluator runs them; the class stays
the Scala it is, and the JVM runs it.

The idea is the one of [Aeneas](https://github.com/AeneasVerif/aeneas) for Rust (the compiler's view of the program,
translated to a pure lambda calculus, printed for a proof assistant), scoped to what can be held to one meaning in
Scala, in the term and in Rocq.

Statements, and the contracts of types, are written with the DSL: a statement needs `forall` and `exists`, which
have no Scala value, so the one language that says them says everything that is stated. Plain Scala is the code;
the DSL is what is said of it.

## The pipeline

```text
Scala source
   │  scalac (types, overloads, implicits, inlining resolved)
   ▼
class file ──────────────────────────────► the JVM              (what production runs)
TASTy (the class as it was typed, bodies included)
   │  the compiler (`dsl.compiled`), as the model is built: one term operation per construct,
   │  a `NotRead` naming the file and line at any construct it does not read
   ▼
term (`core.term`: FrFlow's typed lambda calculus over the vocabulary; `Expr` is its initial form)
   ├──► the evaluator (`eval.term.Evaluate`)                    (the term's value in Scala)
   └──► the Rocq printer (`proof.rocq`)                         (the definition Rocq proves things of)
```

The term is the AST. It is not a new one: a class is read into the term language every model is written in
(`Sym`, the algebras of `core.term.algebra`), so everything after the compiler is unchanged: validation, the
obligations, the generated modules, the decisions, the fingerprints.

### One compiler, in final form

From the TASTy to Rocq's text there is one way a stage is written: an algebra (a trait of operations over an
abstract carrier) and its interpreters. Nothing in between is a tree that a later stage takes apart.

```text
TASTy
  │ the reader (`dsl.compiled`): typed elaboration. Every term is held with its type's representation
  │ (`Term[A]` = `Final[A]` + `RocqType[A]`); where an operation needs a truth value, a list, a pair, the term
  │ is asked what it was compiled as and refused with its place if it is anything else (`Readings`).
  ▼
Final[A] = [T[_]] => Sym[T] => T[A]          the model: one term, read by every interpreter of `Sym`
  ├── Evaluate            T[A] = Run[A]                 its value (examples, the tests of the compiler)
  ├── ToExpr              T[A] = Int => Expr            its initial form, for the analyses that need one
  ├── Projected, Decided, Joined                        Final => Final, each a `Forward` (`fwd`, `bwd`)
  └── ProverTerm[E]       T[A] = Scope => E             written for the prover into any `Syntax[E]`
                                  │
Syntax[E]                         ▼                     the prover's syntax, one operation for each form
  ├── Tree                E = LExpr                     the form a generated module is kept in
  ├── RocqSyntax          E = RocqTerm                  Rocq's text
  ├── Notation            E = String                    the text a node's content is signed in
  ├── Mentions, Identifiers, Params, Assumed            what a term names, binds, assumes
  └── Shapes[E]           E = Shaped[E]                 any of these, each term kept with what it is
```

Two things make the stages compose without a tree:

- **A body is read once and run in a context.** The term language takes a binder's body as a function of its
  variable. The reader compiles the body once, over variables of its own, and each interpreter is handed them by
  the binder that gives them their values (`Once`, over the `Forward` interpreter `Substituted`).
- **What a stage asks of a term it has written, the term carries.** An optimization reads whether a term is a
  pair just made or a truth value written out; the prover's interpreter reads whether a term is a call it can
  add an input to. Each keeps that beside its result (`fwd` puts a term in with nothing known, `bwd` takes it
  out: `core.term.optimize`; `Seen[E]` for the prover's syntax). So the lowering is one for every `E`:
  `SyntaxLawsSuite` writes each generated term straight into the notation and gets the text of its tree.

The tree `LExpr` is the syntax's initial form: one interpreter among the others (`Tree`), read by any of them
(`into`). A generated module is kept in it because several read it at different times: Rocq's printer, the
content's printer, the imports, the audit.

No macro runs where the class is lifted, no Scala is generated, and no compiler option is needed: the input is the
TASTy the Scala compiler wrote beside the class file, so FrFlow never resolves a name or an overload itself.

## What holds the Scala and the term to one meaning

The compiler translates construct by construct, and reads only Scala whose value cannot depend on anything the
term does not have:

- State is the class's own fields, changed by its `update` members; inside a member only `val`s, and only calls of
  the operations listed below and of the members of the structures the class holds. A `lazy val`, a loop, or a
  call of any other method is not read.
- Total: no operation read can throw or fail to end. `head`, `get`, `apply(i)`, division and `throw` are not read; a
  `match` must cover every case of its enum, and has no guard.
- Numbers are `BigInt`, which Rocq's `Z` is. `Int` and `Long` have no `FrSpec`: they wrap around, and `Z` does not.
  An `Int` is read only as a constant given to `BigInt(…)` or as a list's length there.
- Equality is data's. `==` is read between two values of one type whose `equals` is the compiler's (a case class,
  an enum, the standard immutable types), which is Rocq's `=`. `FrSpec.derived` refuses a type that defines its
  own `equals`.
- No value from outside: a member's inputs, the class's fields, its own values, and the methods it calls (their
  bodies read in turn).
- Maps and sets are read at a key or a member, never iterated: their order is not a value of the term.

Since nothing read can fail or diverge, and a member's effect is only its own class's fields, the order Scala
evaluates an expression in cannot be told from the term's value.

**What is still trusted.** The Scala compiler and the JVM, and Rocq's kernel; the compiler of this document, which
is tested and not proven; that inputs are data (no `null`, strings well formed); and the assumptions the developer
accepted. `check` runs a model's examples on the terms read from the class and in Rocq; it does not run the class
itself.

**How the compiler is tested.** `frflow.eval.agree` holds classes with a member for each kind of Scala in the table
below, and one that changes state and holds two structures. Each member is run on the JVM on drawn inputs, and the
result (and the state after) is stated as an example: the terms compiled from the TASTy must give the same
(`AgreeExamples`, in `sbt test`), and so must the Rocq generated from them (`AgreeRocqSuite`, in `sbt rocqTest`),
which also must not show the opposite, and must show the opposite of a result the class does not give. It covers
the classes written there on the inputs drawn, not every program.

## `FrSpec`: a type's spec and contract

Every type a value of compiled code has must have an `FrSpec`. It is the type's `RocqType` (what the type is in the
term language and in the prover) with its contract: the rule every value of the type meets.

```scala
final case class Order(id: OrderId, sku: Sku, units: BigInt, amount: BigInt)

object Order:
  given FrSpec[Order] = FrSpec.derived[Order].where(o => o.units > 0 && o.amount > 0)
```

- `derives FrSpec` (or `FrSpec.derived[T]`) gives a case class or an enum its spec with no contract, as
  `derives RocqType` gives its `RocqType`. The standard types' specs are given (`Boolean`, `BigInt`, `String`,
  `Unit`, and `List`, `Option`, `Set`, `Map`, pairs and `Either` of types that have one).
- An id has a type of its own: `opaque type PaymentId = String` with
  `object PaymentId extends FrSpec.Opaque[PaymentId, String]`, both at the top level of one file. The companion
  makes a value (`PaymentId("p1")`), reads it (`id.value`) and gives the spec, that of the type it is over: Scala
  tells a payment's id from a card's, and the term language and Rocq read each as the string it is.
- `where(v => …)` states the contract with the DSL, over a `Term` of the type: its fields, the DSL's operations,
  `forall` and `exists`. It is what a statement's formula is written in.
- `contractOf[T]` is the contract as a node's formula, `always[T]` of the rule. The developer decides it as any
  statement: an assumption for a type whose values come from outside, a claim for one the code makes (Rocq then
  proves every value the covered code makes meets it, `made_`). From there it is FrFlow's `always[T]`: a hypothesis
  of every statement about such values, and what the tests' generated values meet.

A spec does not put its contract into the model by itself: only the developer's signed decisions do, so a contract
enters when a node states it.

## What the compiler reads

| Scala | Term |
|---|---|
| `true`, `false`, a string constant, `BigInt(3)` | a constant |
| `a && b`, `a \|\| b`, `!a` | `and`, `or`, `not` |
| `a == b`, `a != b` (one type, data) | `eq`, its negation |
| `a + b`, `a - b`, `-a` (read `0 - a`), `<`, `<=`, `>`, `>=` on `BigInt` | `add`, `sub`, `lt`, `le` |
| `if c then a else b` | `cond` |
| `val x = e; body` | `let` |
| `C(a, b)`, `new C(a, b)` (a case class, an enum's case), `Shape.Empty` | `construct` |
| `r.field` | `field` |
| `r.copy(f = v)` | `copy` |
| `x match { case C(a, b) => …; case c: D => …; case _ => … }` (an enum) | `cases` |
| `o match { case Some(x) => …; case None => … }` | `foldOption` |
| `Nil`, `List(a, b)`, `x :: xs`, `xs ++ ys`, `xs :+ x`, `BigInt(xs.length)` | `nil`, `cons`, `append`, `length` |
| `xs.forall`, `exists`, `filter`, `find`, `map`, `flatMap`, `foldLeft`, `contains`, `isEmpty`, `nonEmpty` | the same |
| `None`, `Some(x)`, `o.forall`, `exists`, `map`, `fold`, `getOrElse`, `contains`, `isDefined`, `isEmpty` | options |
| `m.get(k)`, `m.getOrElse(k, d)`, `m.updated(k, v)`, `m.contains(k)` | maps |
| `s.contains(x)`, `s + x`, `s ++ t` | sets |
| `(a, b)`, `p._1`, `p._2` | pairs |
| a call of an `inline def` | its body, where it is called |
| a call of an ordinary method of the developer's (`b.span`, `Rules.free(held, r)`) | its body, where it is called |
| a call of a member of a structure the class holds | a call of that structure's word |
| a lambda given to an operation above | a binder |

[ROCQ.md](ROCQ.md) says how each term reads in Rocq. An ordinary method is read from the TASTy of its own class;
a method that calls itself is a recursion, which is not read. The standard library's methods are never read this
way: only the operations in the table are. Anything else is a `NotRead` at the construct, saying what is not read.

## Services: code that changes a store

A service method that changes state is read the way Aeneas reads `&mut`: the state passed in and returned, with no
state monad. A service is written as a structure: a Declaration of a trait, defined by a class.
[The link shortener](../examples/links/README.md) is one such structure, three members with claims on each and on
how they relate; [the payment stream](../examples/payments/README.md) is a processor over three services, proven
through redelivery, a crash at any step and a second instance. The files compile with capture and separation
checking; what uses the checkers is experimental (`-experimental` for the project, or `@experimental` on the
definitions).

### A structure: a value with members

A structure is a value with members, some of them functions. A trait says what members it has, a `Declaration` of
the trait's type is the structure in the model, the claims are on that word through its members, and a class that
implements the trait is its Definition. The word is logic's: the trait is a signature, the claims a theory over
it, the class a structure the theory is proven of. A service is written as one.

```scala
trait Links extends caps.Mutable:                                      // the members: nothing of FrFlow's
  update def shorten(url: Url): Code
  def resolve(code: Code): Option[Url]
  update def remove(code: Code): Unit

object Links:
  val shortener = Declaration[Links]("the link shortener: …")         // the structure in the model
  val shortenedCodeResolves = Node.claim("The code a URL is given leads to that URL.")(
    forall((u: Term[Url]) => shortener.shorten(u).andThen(code => shortener.resolve(code)) === some(u)))

final class RetiringLinks(var issued: List[Link], var retired: List[Code]) extends Links: …   // a value for it

FrModel("Shortener")(…, shortener.define(lifted[RetiringLinks]))
```

- `Declaration[T]` of a trait of the developer's is typed by the trait's members: each is called in a statement
  as the trait declares it and gives a `Call`. A `Call` is the member's result (`result`); `after` is the
  structure once it is made; `in(state)` makes it on a given state of the structure; called plainly it is made on
  the structure as it stands (`limits.current`). Each member is a word of its own (`limits_authorise`): a
  function of the structure that gives the result, and of an `update` member the structure after it.
- A trait with a member that changes it extends Scala's `caps.Mutable` and marks that member `update`, in a file
  with capture and separation checking. A trait no member changes extends nothing (`trait Pricing { def
  price(item: Item): BigInt }`): it is taken for a structure when it is not sealed, has no `FrSpec` of its own,
  and its members are over domain types. Any other type declared is a plain word.
- A claim is said of the structure in every state: "the structure as it stands" is a variable the claim is closed
  over. So a claim is one that code holding the structure can rely on, whatever state it holds it in; and a fact
  of every state ("no card is over its limit") is stated as what each call keeps.
- `lifted[RecordedLimits]` compiles the class from the TASTy the Scala compiler wrote beside its class file, as
  the model is built. TASTy is the class as it was typed, bodies included. FrFlow's compiler (`dsl.compiled`)
  opens the file (`Inspect`, over `scala3-tasty-inspector`, which a project that builds a model names as a
  dependency), walks each member's tree, and builds the member's term: one operation of the term language for
  each Scala construct it reads. No macro runs where the class is lifted, no Scala is generated or compiled, and
  nothing must be kept by the compiler; a class in a library's jar is compiled the same way. A type's `FrSpec` is the one its companion gives, found on the class's class loader
  (`Specs`). Each body is compiled once, while the file is open (`Once`); Scala the compiler does not read in
  a type is a `NotRead` there, naming the file and line, and a member whose body it does not read is known by
  the code read alone (below). It reads what the table above lists, a `match` on an enum or an
  option included (`CompileMatch`).
- The class is read member by member. Its state is a record named as the trait, a field for
  each of the constructor's; each member's body is read into a function of that record. `limits.define(…)`
  gives each member's word its code, and Rocq proves the code meets every claim that mentions the member. Where
  the member's values all have a reading, the claim is stated and proven of the class's code as it runs
  ("A claim proven of the code as it runs", below); the function read from the body is then what the evaluator
  and the examples run, and what a call under one schedule (`call.among(between)`) is stated over.
- A class made with other structures is given their words, in the order its constructor takes them:
  `lifted[StreamPaymentHandler](limits, ledger, offsets)`. A call of a member of a structure it holds is a call of
  that word's member, written as a statement of its own in a member that changes the class (`val cost =
  pricing.price(item)`), so in Rocq the class's code is a function of any members that meet the claims on them,
  and it is proven from those claims. One class is given for a trait in a model: the trait's record is that
  class's fields.
- A claim on a structure made of others is said through their interfaces, asked as it has them:
  `ledger.posted(p.id).in(handler.handle(p).after)` is `posted` of the ledger the handler holds, after the call,
  and a structure read as it stands beside its holder (`ledger.total` beside `handler.handle(p)`) is the one
  held. So a trait needs no member for the proofs' sake: `PaymentHandler` has `handle` alone, and what a claim
  needs more than once ("a payment is applied") is a definition in the model. Which structure holds which is said
  where the class is lifted with their words; one read as it stands beside two holders is refused.
- Holding composes, so what is passed to a constructor is reached however far down. A counter's class is given a
  basket, whose class is given a price list: `pricing.price(i).in(counter.ring(i).after)` is the price list of the
  basket the counter holds, and `pricing.price(i)` beside `counter.ring(i)` is the same one as it stands. In Rocq
  it is each holding's word applied in turn (`basket_holds_pricing (counter_holds_basket counter)`), a word being
  the class's field read. `basket.in(state)` is a held structure whole, as its holder has it, for saying the way
  one holder at a time (`pricing.in(basket.in(counter.current))`); a structure held more than one way from a
  holder is refused until the way is said. Such a claim is proven from the claims on what is held, which are
  stated as its parts (`.refines`). The test model is `CounterModel`, proven in `PricesRocqSuite`.
- A member that changes the structure takes steps: a class that holds no structure makes its change in one, a
  class made of structures takes one for each call it makes of a member that changes one of them. `call.steps`
  is each step, the structure as the step found it and as it left it; a crash leaves the structure as one of
  them did. `call.amongOthers(run => …)` says what holds of every call made among other callers, who may act
  before each step; `run.steps` is its steps and `run.others` what the others did before each, for a claim to
  say what it takes of them. What it takes, a claim over the structure's own steps shows it grants. Where the
  member's values all have a reading, this is stated over the code as it runs ("A call among other callers",
  below).
- `call.among(between)` is the call under one schedule, for an example: the others leave the structure as
  `between` says before a step, by the step's number. It is evaluated on the function read from the body, where
  a step is each call the class makes of what it holds (a query too) and nobody acts before the first.
- An example gives a state as an object of the class:
  `limits.holding(RecordedLimits(BigInt(100), Nil))`, and a schedule as `limits.nobody.updated(BigInt(2), left)`.
  The evaluator holds a state as its fields' values, so two states are equal when their fields are.
- A member no claim mentions has its code (an example may call it), and nothing is proven of it.
- A structure's states are typed by the structure's name (`limits.State`, `limits.Schedule`), not by its trait:
  Scala's capture checking reads a `caps.Mutable` trait named in a type as a capability.

A structure no class is read for is `provided` (`ledger.provided`, listed in the model as a Definition is): one
from a library or behind a remote call, known by what is assumed of it (`Node.assumption`, said of it in every
state as a claim is). A class that holds it is read and proven from those assumptions. The model is valid; Rocq
does not build it yet, since a structure with no class has no type in the generated modules.

Not built in this shape: `defineTested` for a structure (a class FrFlow cannot read, tested against the claims);
the class's Scala run against the term read from it on generated cases; two classes for one trait in one model; a
member of more than three inputs (two, for its steps).

### A claim proven of the code as it runs

A claim that mentions a member of a class is stated over the code read into A-normal form
([CODE.md](CODE.md)) where every value the member takes, gives and holds has a reading. No term compiled from the
member's body takes part in such a statement.

**Readings** (`FrFlow/Code/Reading.v`; generated `FrFlowGen/<Model>/Readings.v`). A reading of a type `X` reads a
value of the machine, in a heap, as a value of `X`, or not at all. The generated file has one per type of the
model that has one:

| Scala | Read as |
|---|---|
| `String`, an opaque type over it | `string` |
| `BigInt` | `Z` |
| `Boolean` | `Prop` |
| `Unit` | `unit` |
| `List[A]`, `Option[A]`, a pair | the list, option or pair of what `A` is read as |
| a case class, the class given for a structure | a record: an object of the class, each field read |
| an enum | an inductive type: an object of the class of one of its cases; of a case with no field, the object the enum's module holds for it |

A type with no reading: `Int`, `Long`, a map, a set, `Either`, a tuple of three or more, a function, a sealed
trait with an `object` among its cases. A member that takes, gives or holds a value of such a type is stated as
before, over the term compiled from its body.

*A case with no field* (`Delivery.Collected`) is one object. Scala makes it when the enum's module
(`Delivery$`) is initialised and keeps it in the module's field of the case's name; a `match` on it compares
objects (the Scala 3 Reference, "Enumerations"). The machine does the same, so the reading speaks of the module:
the generated `e_<Type>` says where the module's object is, the module's class, the class of those objects and
the cases' names, and a value is read as the case whose field of the module holds it (`Reading.r_cases`). Such a
reading is only meaningful where the module is initialised (`Reading.cases_made`), and that is part of what a
call is taken from (below).

**The statement.** A claim is a proposition over functions on typed values, one function for each member it
mentions (`<node>_claim`). A member that does not change its object is a function `State -> args -> Result`;
one that does (`update`) is `State -> args -> Result * State`. The obligation asks the claim of every function
a method of the code computes:

```coq
Definition commitMovesPast_Obl_impl : Prop :=
  forall (committed : ConsumerOffsets -> Z) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets),
  Computes.computed Code_offsets_committed (fun state arguments => (committed state, state)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  commitMovesPast_claim committed commit.
```

`Code_offsets_commit` is the method as the model's generated file of readings describes it
(`FrFlowGen/<Model>/Readings.v`, a `Computes.method`): what runs a call of the code, the method by the name the
code's module gives it, and how the object, the arguments and the result are read as typed values.

```coq
Definition Code_offsets_commit :=
  Computes.Method_of Code_run r_ConsumerOffsets (Computes.p_cons Reading.r_Z Computes.p_nil) Reading.r_unit
    CommittedOffset.commit.
```

`Computes.computed` (`FrFlow/Code/Computes.v`) is said over the machine's runs alone. A *call* of a method is a
run in which one thread calls it, alone, from a state where the object and the arguments are read as typed
values and the module of every enum those readings speak of is initialised (`Computes.ready`), and which
returns a result and leaves the object read as typed values. A call made before such a module was first named
is not among them: nothing is claimed of it. A function is *computed* by the
method when, of every object and arguments some call is of, what the function gives is what one of those calls
gave and left.

**The proof** is written by hand, in the node's proof file. A statement over the code that has no proof is left
open at once (`frflow_by_hand`); no search is run on it. A proof may use either of the following, or both.

1. *Go through the code.* A lemma about a call names the code as `Code_run`, a method and a class by the names
   the code's module gives them (`CommittedOffset.commit`, `CommittedOffset.class`), and no more than it needs:
   `evaluates Code_run method receiver arguments property` and `evaluates_to … value` say what a call that only
   computes gives, whichever thread makes it and whatever the state, which it leaves as it was; a receiver of a
   class without fields is any `object Class.class`. A call that reads or changes the state is stated with
   `total Code_run thread (Code_run (Method method) (VList (receiver :: arguments))) state post`, which names
   the thread and the state. The rules of `FrFlow/Rules/Alone.v` take a function of the code step by step, from
   a state in which its arguments are read; each reads the code from the goal: `alone_enter` (a method, from its first step), `alone_run` (as far as
   the code goes by itself), `alone_branch`, `alone_called` and `alone_called_as` (a call, by a lemma proven of
   what it runs; the second where the call names a trait's member), `alone_into` (a call, run in place),
   `alone_compare` and `alone_compared` (two objects of different classes compared, by the first's `equals`),
   `alone_assign` (a field written), `alone_make`, `alone_made` and `alone_parent` (an object made),
   `alone_entering` and `alone_reentered` (a class's initialisation, begun by the thread and met again by it),
   `alone_init_among` (the initialiser of an object of a class written in a method), `alone_end`. A value read as an enum is taken apart by `read_enum`, a goal for each case, and what a call
   takes of an enum's module by `cased_open`. `FrFlow/Rules/Collections.v` has
   the rule of each operation of a list that takes a function (`alone_find`, `alone_filter`, `alone_exists`,
   `alone_map`, `alone_fold`, `alone_contains`).
2. *Name a function and prove it is what the method computes.* `Computes.models` says that every call of the
   method from a readable state ends with what a named function gives. Where it is proven, any function the
   method computes is that one (`Computes.computed_model`), and the claim is then a statement about a function
   written in Rocq. The shared lemmas of a model (`Proofs/<Model>/Lemmas.v`) hold these: for each member a lemma
   that it is modelled (`Lemmas_<member>_runs`) and the equation that follows, its model lemma
   (`Lemmas_Model_<member>`, the member named as statements bind it: `Lemmas_Model_limits_authorise`).

   A function with a recursion is written in `Lemmas.v` itself (`Definition`, `Fixpoint`), the one file of
   proofs that may hold one; no generated statement mentions it.
3. *State a contract and prove it of every call.* `Computes.meets M requires ensures` says that every call of
   the method from a readable state that meets `requires` ends, with a result and an object after it that meet
   `ensures`. What any function the method computes gives then meets it (`Computes.computed_meets`). No
   function is named.

The second and the third are tools, not requirements: the statement mentions neither a named function nor a
contract. `modules/testing/src/test/rocq/Proofs/Sorting/sortedAscends.v` proves one claim both ways.

A member whose body is Scala no define holds (a method that calls itself, a list taken apart, an `Int`) is
known by the method of the code read alone: its claims are asked of that code, as above, and an example about
it is evaluated in Scala by the class itself, called on the JVM. Its types are still read, and Scala they do not
hold is a `NotRead`.

**Examples and conditions.** An example, and a condition shown possible, about such a member are asked the same
way: of every function the code computes for it (`Whole/Spec.v`, `forall member…, Computes.computed … ->`). No
term compiled from the member's body stands in them. FrFlow's automation does not go through code, so Rocq
decides such a statement only where it is told what the code computes: where every member the statement
reaches has a model lemma, each is replaced by the function its lemma gives (`frflow_modelled`, `modelled_by`,
in `FrFlow/Code/Computes.v`), a member before the members its code calls, and the statement is then decided as
one about functions written in Rocq. Where a member has none, an example is not tried and a condition is not
shown. A model lemma is of the member and of the members its method calls, each taken to be
computed by its method:

```coq
Lemma Lemmas_Model_handler_handle handle authorise post commit :
  Computes.computed Code_handler_handle (fun state arguments => handle state (fst arguments)) ->
  Computes.computed Code_limits_authorise (fun state arguments => authorise state (fst arguments)) -> … ->
  forall s p, handle s p = ….
```

What is met through model lemmas counts only while every shared lemma is proven.

**A class that holds structures.** Where the holder's own member is stated over the code, so is each member of a
held structure that the claim or one of its parts mentions: it is tied to the code of the class given for that
structure. The parts' claims are hypotheses about those same functions, so a holder's claim is proven from them:

```coq
Lemma moneyIsConserved_Proofs_impl : moneyIsConserved_Obl_impl.
Proof.
  unfold moneyIsConserved_Obl_impl, moneyIsConserved_claim.
  intros total handle post Ctotal Chandle Cpost keeps h p.
  destruct Lemmas_authorise_computed as [authorise Cauth]. destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_ledger_held. cbn.
  destruct (classic (fst (authorise (PaymentHandler_limits h) p))) as [yes | no].
  - rewrite (ite_true _ _ _ yes). apply keeps.
  - rewrite (ite_false _ _ _ no). reflexivity.
Qed.
```

`Lemmas_Model_handler_handle` says what `handle` computes by any functions the code of the limits, the ledger and the
offsets computes; it is proven once, by going through `handle`'s code and applying at each call the lemma about
that method's run (its result, the object after it, and that every object of another class is as it was). `keeps`
is the part `postKeepsTotal`, said of `post`. The claim is proven of the classes the model gives: a structure
held is the class given for it, not any structure that meets the claims on it.

**A call among other callers.** `call.amongOthers(run => body)` is a word of the member,
`<structure>_<member>_amongOthers`, applied to the state, the arguments and `body` as a function of the run. In
an obligation asked of the code the word stands as what the code's runs say (`Computes.among_all`):

```coq
noStepMakesMoney_claim
  (fun state argument0 => Computes.among_all Code_handler_handle
     (Computes.calls_of Code_table [Member "payments.RecordedLimits" "authorise" …; …])
     (Computes.vals Code_table) state (argument0, tt))
  ledger_total streamPaymentHandler_ledger_held
```

- *A step* is a call of a member that changes a structure the class holds (`Computes.calls_of`, by the methods
  of the classes given for them); of a class that holds none, the call of the member itself.
- *A run among others* (`FrFlow/Rules/Among.v`, `among`) is the thread's run on the machine in which, at each
  step, the others move first and the step then runs alone to its return. Between two steps the thread moves as
  the machine does. The run tells, for each step, the state the thread had come to, the state the others left
  and the state the step left.
- *What is taken of the others' moves* (`Computes.left_by`), and nothing more: the state they leave is one the
  thread can go on from; every object is still there, of its class, each field the code declares a `val`
  holding what it held (`Computes.vals`; the Scala Language Specification, 4.1); the arguments are read as
  they were; the object is read as a typed value. What a claim takes beyond this it says of `run.others`.
- `Computes.among_all st a B`: every such run of the member, on an object and arguments read as `st` and `a`,
  that returns gives a result; the result, the object after, the steps and the others' moves are read as typed
  values (`run`: `((result, after), (steps, others))`, a step from the object the others left to the object
  the step left, a move from the object the thread had come to); and `B` holds of them.

The proof is by rely and guarantee (Jones, "Tentative steps toward a development method for interfering
programs", 1983). `Total.total` takes what is relied on of the others and guaranteed of each step
(`Total.interference`): a call that is no step runs in place, and a step is proven from every state the others
may leave, with its guarantee (`Total.total_apart`). `Computes.among_rg` gives `among_all` from the method gone
through under them: in every run in which each of the others' moves is one relied on, each step is one
guaranteed. The rules of `FrFlow/Rules/Alone.v` for it: `among_moved` (the others move: what is read again,
and what a `val` still holds), `among_called_as` (a step, by a lemma proven of what it runs alone),
`among_guarantee`. Of a member that is its own step, `Computes.among_one` gives `among_all` from the function
the method computes: the others move once, before it.

Three things differ from a schedule of an example (`call.among(between)`): the others may act before the first
step too; what they leave is held to what is listed above, where a schedule may name any state; and only the
calls that change a held structure are steps.

**A call through a trait.** The trait a structure is declared by is not among the files read. A member called
through it (`limits.authorise(payment)`, `limits.dailyLimit`) is run as the method the object's class has for
it, or as the read of the value the class holds under that name (a `val` implements a member without parameters,
SLS 5.1.4); on an object of no class of the code it is a call outside the code (`Prims.call_override`).

## Compared with Aeneas, and with Stainless

Aeneas reads Rust's MIR after borrow checking and turns loans into values passed and returned, so the pure
translation of an imperative program is a consequence of the type system. Scala's counterpart is experimental
(capture and separation checking, which the traits of structures use); beyond it purity is a convention. So FrFlow
reads only the Scala that is pure by its form (the list above), and refuses the rest. That is the same trade as
Stainless's "PureScala", with two differences: the proofs are in the repository beside the refinement graph, in
Rocq, and the property proven is not a contract annotation on the function but the claims of the graph above it.

## What is not built yet

1. **A developer's own class run against its term.** FrFlow's suite runs its own classes on the JVM against the
   terms and the Rocq read from them (above). `check` does not do the same for a project's classes: it would draw
   inputs for each member, run the class, and report the first case the two differ on.
2. **Recursion.** The term language has no fixed point (iteration is a list's operations). Structural recursion on
   a list or an enum needs one operation added to `core.term` and its three interpreters; general recursion needs
   a measure, stated beside the function.
3. **A function outside a class.** A decision rule that is not a member of a structure is written with the DSL
   (`define`) or tested (`defineTested`). Compiling a plain function from its TASTy, as a class is, is not built.
4. **Members known by their contract.** A method whose body is not read (a class with its own data structure, a
   library's) as an open function of the term language, known to Rocq only by the type's contract, its Scala tested
   against the contract. This is `defineTested`'s meaning, given per member.
5. **More of code that changes state.** Not yet: a class FrFlow cannot read given for a structure and tested
   against its claims, a loop, a failing call, a search for the schedule that breaks a contract, and a contract
   over two calls at once (a call among others is read one call at a time).
6. **More of Scala.** `Int` and `Long` with their bounds proven, strings' operations, tuples taken apart in a
   pattern, generic functions, the rest of the collections.
7. **More readings.** `Int` and `Long`, a map, a set, `Either`, a tuple of three or more: a member over one of
   them is still stated over the term compiled from its body. That an enum's module, once named, holds its
   cases as `e_<Type>` says is not proven by FrFlow: it is what a call is taken from. It can be proven of a
   model's enum by running the module's initialiser (`Proofs/Rates/Lemmas.v`, `Lemmas_Delivery_made`, in
   FrFlow's tests); no obligation asks it.
8. **More of other callers.** A claim over other callers (`call.amongOthers`) is stated over the code as it
   runs; a schedule of an example (`call.among(between)`) and the steps of a call not made among others are
   still evaluated on the function read from the body. The other callers act only before a step, a step being
   a whole call of a held structure's member: callers that are threads of the machine, acting inside a step,
   are not built. Nothing is proven of whether a call among others returns, and a condition said inside
   `amongOthers` (`A` in `A implies B`) is not shown possible: no run of the code is exhibited for it.
9. **One reading of a class.** The evaluator and the examples run the function read from the body, not the code
   in A-normal form. Until they do, a class is read twice, and what holds the two readings together is the
   suite that runs both (above), not a proof.

## Where the code is

| What | Where |
|---|---|
| `FrSpec`, `Contract`, `contractOf` | `modules/dsl/src/main/scala/frflow/dsl/lifted/` |
| `lifted[Class]`, `holding`: a class compiled from its TASTy as the model is built | `modules/dsl/src/main/scala/frflow/dsl/compiled/` (expressions) and `compiled/steps/` (state, steps, members) |
| The term language and its interpreters | `modules/core/src/main/scala/frflow/core/term/` (`algebra`, `language`, `interpret`, `optimize`) |
| The prover's syntax, the lowering into it, its interpreters | `modules/proof/src/main/scala/frflow/proof/prover/` (`ast`, `term`, `lower`) and `proof/rocq/` |
| A structure's Declaration, `Call`, `State` | `modules/dsl/src/main/scala/frflow/dsl/structure/`; `StructureSuite`, `FrSpecSuite` |
| What a method of the code computes; readings; rules for code run by one thread | `modules/proof/rocq/FrFlow/Code/` (`Computes.v`, `Reading.v`) and `FrFlow/Rules/` (`Total.v`, `Alone.v`, `Collections.v`, `Sequential.v`) |
| Which members are stated over the code, and the generated readings | `modules/proof/src/main/scala/frflow/proof/terms/` (`Computes`, `ReadAs`), `proof/rocq/ReadingsModule.scala`; `ComputedSuite` |
| A service proven of its claims | `examples/links/`; `LinksSuite`; `LinksRocqSuite` and the other Rocq suites in `frflow.project.services` |
| Services proven among other calls | `examples/payments/`; `PaymentsSuite`; `PaymentsRocqSuite` |
