# Vampagda: Vampire proofs in Agda

<p align="center"><img src="vampagda.png" alt="Agda and Vampire are friends" width="420"></p>

This repository is home to a project that automates Agda proofs. We
translate a goal to the automated theorem prover
[Vampire](https://github.com/vprover/vampire), and turn the proof that
Vampire finds back into an Agda term, which Agda then type-checks like any
other. The round trip is not trivial: Agda is an intuitionistic higher-order
logic, whereas Vampire works in classical first-order logic. We are exploring
which practical fragment of Agda can be handled in this way. So far, that is
equational reasoning with hypotheses and predicates, over first-order
symbols and simple algebraic datatypes (without parameters or indices, and
with first-order constructors, such as `ℕ`). See
[the supported fragment](#the-supported-fragment) below for the details.

## How to use it

The main entry point is the macro `by-vampire`, which proves a goal from a
list of hints: lemmas in scope that Vampire may use. The macro translates
the goal and the hints into a first-order problem in SMT-LIB and runs
Vampire on it. Then [isinglass](https://github.com/MichaelRawson/isinglass)
reconstructs Vampire's proof as an Agda term built from the hints with
`sym`, `trans` and `cong`, and the macro fills the hole with that term.
Since Agda checks the term itself, there is no need to trust Vampire.

Here is the uniqueness of the neutral element of a group:

```agda
{-# OPTIONS --allow-exec #-}
open import Relation.Binary.PropositionalEquality
open import Vampire

postulate
  V     : Set
  ze    : V
  _+_   : V → V → V
  -_    : V → V
  assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
  neutl : ∀ u → ze + u ≡ u
  negl  : ∀ u → (- u) + u ≡ ze

ze-uniq : ∀ u v → u + v ≡ v → u ≡ ze
ze-uniq = by-vampire (neutl ∷ negl ∷ assoc ∷ [])
```

Running the provers at every check can get slow, so a proof can also be
kept. Replacing the call with
`print-vampire-proof "ze-uniq" (neutl ∷ negl ∷ assoc ∷ [])` writes the proof
to a module of its own and fails with the text to put in place of the call.
After that, the lemma needs neither the provers nor `--allow-exec`.

## The supported fragment

The goal and every hint must have the shape

```agda
∀ x₁ … xₙ → A₁ → … → Aₖ → B
```

where the hypotheses `Aᵢ` and the conclusion `B` are propositions of two
kinds:

- **equations** `s ≡ t`;
- **atoms** `P t₁ … tₘ` of a predicate `P : S₁ → … → Sₘ → Set`, such as
  `NonZero x`. Vampire sees `P` as a function into `Bool`.

The variables `xᵢ` range over sorts, which are types that do not depend on
the variables bound in the formula: `V` or `ℕ` are fine, but `Vec V n` is
not when `n` is one of the `xᵢ`.

The terms `s`, `t` and `tᵢ` are built from variables and symbols, and a
symbol can be almost anything in scope whose type is a function between
sorts:

- postulates and definitions;
- module parameters, record fields and local variables;
- lemmas of applied modules;
- applications to types and functions, such as `map f`, which is a symbol
  of its own, distinct from `map g`.

A hint whose type is a definition is unfolded first, so
`Commutative _*_` from `Algebra.Definitions` works as a hint.

Some sorts are declared to Vampire as datatypes: those defined by a `data`
declaration without parameters or indices, whose constructors take
arguments of other sorts, such as `ℕ` or

```agda
data Tree : Set where
  leaf : Tree
  node : Tree → ℕ → Tree → Tree
```

Mutually defined datatypes are fine too. Numeric literals become
`suc (… zero)`. Vampire knows that constructors are injective and distinct,
and the macro translates those steps with lemmas that it makes along with
the problem. Any other type, such as `List V`, is still a sort, but Vampire
knows nothing about its constructors. The clauses of the
functions in the problem, such as those of `_+_` on `ℕ`, are hints too,
proved by `refl`.

Some things are not supported yet:

- disjunctions, negations and existentials. In particular, `x ≢ y` is not
  supported, but a predicate such as `NonZero` often does the job;
- case analysis on a datatype, which Vampire does with a non-Horn axiom
  that isinglass cannot translate;
- dependent sorts, and quantification over types or functions;
- constructors with function arguments, such as `node : (ℕ → T) → T`. The
  macro accepts `T`, but `node f` is just an opaque constant to Vampire, so
  it cannot use the fact that `node f` and `leaf` are distinct.

The examples in `examples/` show the fragment in action, from group lemmas to
the complex numbers and the derivative of softmax; `examples/README.md`
describes each of them.

## Dependencies

- [Agda](https://github.com/agda/agda) 2.8.0 and its
  [standard library](https://github.com/agda/agda-stdlib).
- [Vampire](https://github.com/vprover/vampire), a recent build: 5.1.2 or
  master.
- [isinglass](https://github.com/MichaelRawson/isinglass), a recent checkout,
  with [SWI-Prolog](https://www.swi-prolog.org/) to run its `ising` script.

Agda only runs programs that are listed in its executables file, so add the
paths of `vampire` and `ising` to `$AGDA_DIR/executables`, together with
`mkdir` and `tee` for `print-vampire-proof`. The file `tools/executables`
explains how. If `AGDA_DIR` is read-only, as it is with Agda from Nix,
`tools/agda-dir.sh` makes a writable one.

## Layout

- `Vampire.agda`: the macros `by-vampire`, `by-vampire-with` (which takes a
  `Config` with Vampire's options, such as its time limit) and
  `print-vampire-proof`.
- `Problem.agda`: the translation of the goal and the hints into a problem,
  and `apply-proof`, for proofs found by running the provers by hand.
- `Smt.agda`: the syntax of SMT-LIB.
- `examples/`: the examples, described in `examples/README.md`.
- `tests/`: golden tests of the SMT-LIB that `Smt.agda` and `Problem.agda`
  print, corner cases of the translation, and the errors for goals outside
  the fragment, described in `tests/README.md`.
- `tools/test.sh`: checks the tests and all the examples, including those
  that are expected to fail.
- `papers/`: the ITP 2026 paper.
