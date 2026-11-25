# Examples for `by-vampire`

Each file checks with `agda File.agda` in this directory, given the setup
in `../Vampire.agda` (Vampire and isinglass in Agda's executables file,
see `../tools/executables`).

- `Example.agda`: group lemmas over top-level postulates, and that a group
  where every element is its own inverse is commutative.
- `Harder.agda`: group lemmas with longer proofs, from the left axioms.
- `Modules.agda`: symbols and hints that are module parameters, record
  fields, lemmas of applied modules, local variables, and `map f`; and
  hints whose types are definitions (`Commutative _*_`, from `Algebra`).
- `Phantom.agda`: a module parameter that only becomes part of a symbol.
- `WithLists.agda`: `Data.List` in scope next to the hints.
- `CustomConfig.agda`: `by-vampire-with` a longer time limit, and without
  isinglass's optimisations.
- `Clauses.agda`: the clauses of the functions in a problem (`_+_`, `_*_`)
  are hints too, proved by `refl`.
- `Datatypes.agda`: ℕ and a datatype of our own are declared to Vampire as
  datatypes, with literals; its injectivity, congruence and distinctness
  steps are translated by lemmas made with the problem.  It needs a recent
  Vampire (5.1.1, master of November 2026): with an older one, isinglass
  cannot translate the proof.
- `Predicates.agda`: an atom `P t₁ … tₙ`, of a predicate `P` into `Set`,
  as a hypothesis or the conclusion of a hint or of the goal: a law of
  inverses that holds only for what is not zero, guarded by `NonZero`.
  Vampire gets the predicate as a function into `Bool`.
- `Softmax.agda`: the derivative of softmax, as automatic differentiation
  computes it, sums to zero.  Vectors are a record (`VEC`) of operations,
  with combinators that sum a vector into each element, and laws, division
  guarded by `NonZero` (unguarded, the laws are inconsistent); Vampire
  proves the theorem in every model, in casc mode.  Vectors of reals of any
  length are a model, built over a record of axioms of the reals, with
  some facts of fields proved by Vampire too.
- `Combinators.agda`: the arithmetic combinators are complete; Vampire
  derives `K`, `C` and `S` from them.  A theorem is an atom of a predicate, `Tm a`, so a
  proof is a combinator term, and normalising it (`C-c C-n`) shows the term
  that Vampire found, through `DISPLAY` forms that hide its types.
- `Pretty.agda`: reading a proof of `by-vampire`, by normalising it:
  rewrite rules on proofs of `_≡_` (`sym (sym p) ≡ p` and the like) make
  it one chain of steps, and `DISPLAY` prints `trans` as `_⊡_`; for
  lemmas of `Example`, among them that a group where every element is its
  own inverse is commutative.
- `Complex.agda`: the running example of the paper.  The complex numbers
  are a record of operations, roots of unity and laws, built over a record
  of axioms of the reals; Vampire proves the laws, in casc mode, with laws
  of the reals and earlier lemmas as hints.  About 20 s.

Keeping a proof, so that a lemma no longer runs the provers at every
check: `print-vampire-proof "name" hints` writes the proof to a module of
its own, `VampireProofs.<module>.<name>` (which needs `mkdir` and `tee` in
the executables file too), and fails with the text to replace the call by,
which applies the proof and imports its module locally.
`apply-vampire-proof` gives `apply-proof M.proof hints` instead, for when
Agda cannot read back the printed terms.

- `Printed.agda`: the call, failing on purpose with the text; it writes
  `VampireProofs/Printed/ze-uniq.agda`.
- `Kept.agda`: the same lemma after the replacement; it needs neither
  `--allow-exec` nor `Vampire`.
- `ComplexKept.agda`: `Complex.agda` with all its proofs kept, by
  `../tools/keep-proofs.py`, which replaces the calls one at a time; the
  proofs are in `VampireProofs/ComplexKept/`.

The manual path, with `vampire-problem` and `apply-proof` from
`../Problem.agda`: the provers are run by hand and their proof is pasted,
so these need neither `--allow-exec` nor the executables file.

- `Manual.agda`: the steps, for a lemma over top-level postulates.
- `ManualRecord.agda`: a hole inside a clause, with record fields, local
  variables and a local hypothesis.

These fail on purpose, with the error in their `-- expect-error:` line:

- `Fail.agda`: a non-theorem; Vampire finds no proof.
- `FailDep.agda`: a dependent sort (`Vec V n`), rejected before Vampire runs.
- `FailHoles.agda`: a step that isinglass cannot translate (a case split on
  ℕ, by Vampire's exhaustiveness axiom); `by-vampire` asks it for a proof
  without holes.

`All.agda` imports `../Problem.agda` and every example expected to check
but `Complex.agda` (slow) and `Pretty.agda` (with `--rewriting`), so
`agda All.agda` checks them in one go; an example whose interface is up to
date is not checked again, nor its macros run.
`../tools/test.sh` checks all of these and `../Problem.agda` from scratch,
the failing ones too, and notes the examples expected to check that
`All.agda` leaves out; `../tools/test.sh --no-provers` only those without
`--allow-exec`.
