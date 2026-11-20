# Examples for `by-vampire`

Each file checks with `agda File.agda` in this directory, given the setup
in `../Vampire.agda` (Vampire, isinglass and `../tools/ising-term.py` in
Agda's executables file, see `../tools/executables`).

- `Example.agda`: group lemmas over top-level postulates.
- `Harder.agda`: group lemmas with longer proofs, from the left axioms.
- `Modules.agda`: symbols and hints that are module parameters, record
  fields, lemmas of applied modules, local variables, and `map f`.
- `Phantom.agda`: a module parameter that only becomes part of a symbol.
- `WithLists.agda`: `Data.List` in scope next to the hints.
- `CustomConfig.agda`: `by-vampire-with` a longer time limit, and without
  isinglass's optimisations.

These fail on purpose:

- `Fail.agda`: a non-theorem; Vampire finds no proof.
- `FailDep.agda`: a dependent sort (`Vec V n`), rejected before Vampire runs.
