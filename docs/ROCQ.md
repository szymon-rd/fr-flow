# Rocq: the prover FrFlow checks with

A project is checked by Rocq 9 (`frflow check`). This page says how a model reads in Rocq, how a check runs it,
what is proven of the examples, and what is left of the move from Lean.

## What is built

- **The printer** (`modules/proof/src/main/scala/frflow/proof/rocq/`). `RocqProject(modules)` takes the modules
  FrFlow generates for a model (`Analysis.modules`: types, definitions, each node's statements and lemmas) and
  gives each as a `.v` file.
- **The library** (`modules/proof/rocq/FrFlow/Base.v`): what the generated definitions are written with (`ite`,
  `List_filter`, `List_foldl`, …) and the tactics the generated lemmas call: `frflow_auto` (every obligation),
  `frflow_witness` (a statement whose witnesses FrFlow gives) and `frflow_example` (an example: the code run on
  the values it gives, then the claims). Code is run as it runs (`frflow_evaluate`): a call once what it is
  given is computed, each `let` once. Rocq's `unfold` would put a `let`'s value wherever it is read and compute a
  step again at each reading. It uses Rocq's standard library alone.
- **The run** (`modules/project/src/main/scala/frflow/project/port/rocq/`), behind the `Prover` port:
  - A build compiles each module asked after every module it imports (the library, the generated modules, the
    developer's proofs), with `rocq compile`, and writes everything under `rocq/_build/`, by the name Rocq loads
    each module by. Nothing is written beside a source.
  - A module is compiled again only when its text, Rocq's version, or what a module it imports was compiled to
    changed. A file's time is not read.
  - A node's tries are a module of their own (`Tries`), which imports what the node states and no proof. It is
    compiled again only when its text or the text of a generated module it imports changed: a change to the
    library does not try it again. Removing `rocq/_build/` does.
  - Builds run at once, and up to `FRFLOW_ROCQ_JOBS` compiles at a time (one fewer than the machine's processors
    when not given); a module is compiled by one build at a time.
  - Rocq stops at a file's first error. A lemma whose proof it does not accept is given up (`Admitted`) in a copy
    under `rocq/_build/scratch/` and the file compiled again, so every lemma of the file gets its own verdict. The
    developer's proof files are never changed.
  - A module is not run while one it imports has a lemma not accepted, or did not read: nothing is proven on top
    of what is not.
  - Each compile runs under a memory limit (`FRFLOW_ROCQ_MEMORY`, megabytes; 4000 when not given). Rocq then
    stops with no word of where; the file is compiled again with each sentence timed, the lemma it had reached is
    reported not accepted ("out of memory") and given up, and the rest of the file is read.
  - Each proof is audited: the generated modules end a lemma with `Print Assumptions`, and what Rocq prints is
    read. A lemma is proven only with its audit, and only when it rests on nothing but the axioms below.
    A node's `holds` (its claim from everything below it) is its `complete` applied to its parts' `holds`. It is
    not audited itself, since that would read every proof below the node again at each node above: `complete`
    is audited, each part's proofs are audited where the part is checked, and a node is proven only once its
    parts are. The module that states `holds` ends with a lemma of `0 = 0` that is audited, so that the node is
    proven only when Rocq read the composition whole.
- **The rules of a proof file** (`proof.reading.ProofRules`): imports and lemmas with their proofs, nothing else.

## How a model reads in Rocq

| The model | Rocq |
|---|---|
| `Boolean` | `Prop`; `if` is `ite`, decided by `excluded_middle_informative` |
| `BigInt`, `String` | `Z`, `string` |
| a case class | `Record Decision := Decision_mk { Decision_card : string; … }` |
| a field read, `d.card` | `card_of d` (a class `Has_card`, an instance for each record with the field) |
| a field replaced | `with_decisions l ds` |
| an enum's case | `Account_OfCard` |
| a constant of a node | `commitMovesPast_Obl_impl` (its path joined, the model's name left out) |
| a list's fold, filter | `List_foldl`, `List_filter` (the library's) |
| a list's length | `Z.of_nat (List.length xs)` |
| a quantifier over members | `forall d, In d ds -> p` |
| a pair's parts | `fst p`, `snd p` |

Rocq has one scope of field names and no namespaces that can be reopened, which is why a field is read through
a class and a constant is named by its whole path. Axioms a proof may rest on: `classic` and
`constructive_definite_description` (the classical `if`), and, where two propositions or two functions are
proven equal, `propositional_extensionality` and `functional_extensionality_dep`.

### A statement's terms, in final form

A statement is written with the DSL as a term, and from the term to Rocq's text there is one way a stage is
written: an algebra (a trait of operations over an abstract carrier) and its interpreters. Nothing in between
is a tree that a later stage takes apart.

```text
Final[A] = [T[_]] => Sym[T] => T[A]          a statement's term, read by every interpreter of `Sym`
  ├── Evaluate            T[A] = Run[A]                 its value (examples)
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

What a stage asks of a term it has written, the term carries: an optimization reads whether a term is a pair
just made or a truth value written out; the prover's interpreter reads whether a term is a call it can add an
input to. Each keeps that beside its result (`fwd` puts a term in with nothing known, `bwd` takes it out:
`core.term.optimize`; `Seen[E]` for the prover's syntax). So the lowering is one for every `E`:
`SyntaxLawsSuite` writes each generated term straight into the notation and gets the text of its tree.

The tree `LExpr` is the syntax's initial form: one interpreter among the others (`Tree`), read by any of them
(`into`). A generated module is kept in it because several read it at different times: Rocq's printer, the
content's printer, the imports, the audit.

Code read from a class is not a term: it is data in A-normal form ([CODE.md](CODE.md)).

## A project's Rocq

```
rocq/
  Proofs/<Model>/<node>.v     the developer's proofs: the only files kept in git
  Proofs/<Model>/Lemmas.v     lemmas the proofs share
  Proofs/<Model>/Whole.v      proofs of what is asked of the theory as a whole
  FrFlowGen/<Model>/…         generated by `check` and `render`; never edited
  _CoqProject                 where an editor finds what the last check compiled
  _build/                     what a check compiled, and what Rocq said of each module
```

A lemma `<node>_Proofs_<obligation>` stating `<node>_Obl_<obligation>` proves that obligation of the node
(`neverCommitsAhead_Proofs_impl : neverCommitsAhead_Obl_impl`); `scaffold NODE` writes the stubs.

An obligation stated over the code read (`Computes.computed … -> <node>_claim …`) is proven by hand: FrFlow
runs no search on it, and it is open until its lemma is written. Its proof file imports the model's
`Readings`, its `Code` and the library's `FrFlow.Code` and `FrFlow.Rules` modules (through `Lemmas.v`, as a
rule).

## Where the examples stand

What `frflow check` gives of each example, from cold, with Rocq 9.3 (`sbt rocqTest` asserts it:
`LinksRocqSuite`, `PaymentsRocqSuite`):

- `examples/links`: everything. Its seven claims are stated over the class's code as it runs
  ([LIFTED.md](LIFTED.md), "A claim proven of the code as it runs") and proven by the proof files in
  `examples/links/rocq/Proofs/Shortener`: `Lemmas.v` goes through each method's code once and says which function
  it computes, and each claim's file is a few lines over that function. `removeChangesOnlyThatCode` is also proven
  from its two parts. The two conditions are shown possible, and the three examples are shown by running the code.
- `examples/payments`: everything. Of its 29 claims, the 24 about members (of the card limits, the ledger, the
  offsets and the three handlers) are stated over the classes' code as it runs and proven by proof files
  (`examples/payments/rocq/Proofs/Payments`). `Lemmas.v` goes through each method's code once; a handler's goes
  through `handle` and applies, at each call of a structure it holds, the lemma about that method's run. A
  handler's claim is then proven from its parts' claims. The five claims about a call's steps and other callers
  are stated over the runs of the code among other callers (`Computes.among_all`) and proven by their proof
  files, from one lemma of `Lemmas.v` that goes through `handle` with the others moving before each step. The
  roots follow. Each of the 15 conditions is shown possible: 13 by the witnesses FrFlow finds and two by the
  values `Proofs/Payments/Whole.v` gives; a condition said inside `amongOthers` is not asked. The eight examples
  are shown by running the code, and none is contradicted. About 12 minutes.
- The test models (`PricesRocqSuite`, one of them a structure reached through the one that holds its holder;
  `SeededSuite`): proven, their examples shown from the claims.

## Rocq on a machine

The newest Rocq is installed through opam (`opam install rocq-prover`), on the system's OCaml; a check calls
`rocq`, or what `FRFLOW_ROCQ` names.

## What is left

1. **The notation of signed content.** Lean is gone: its library, the Lean proofs of auth and payments, and the
   names in the sources (`RocqType`, `proof.prover`). One trace is kept on purpose, below.

A node's signed content is the text of its formula in the notation the Lean printer wrote. It stays printed that
way (`proof.prover.term.Print`, from an AST in that syntax, which Rocq is printed from too), so no decision in a
ledger is reopened by the move. Printing content in another notation reopens every decision once; it is a decision
for the developer.
