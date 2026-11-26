# Tests

`../tools/test.sh` checks every file here from scratch, together with the
examples. A file passes if Agda accepts it or, if it has a line
`-- expect-error: TEXT`, if Agda rejects it with `TEXT` in the message.

Golden tests, without the provers:

- `SmtTests.agda`: printing SMT-LIB commands, and a small program.
- `ProblemTests.agda`: the problem that `smt-problem` makes of a goal and
  its hints, for each kind of symbol and formula: top-level postulates,
  module parameters, record fields, local variables and hypotheses, lemmas
  of applied modules, a phantom parameter, `map f`, and predicates.

Corner cases of the translation:

- `Modules.agda`: symbols and hints that are module parameters, record
  fields, lemmas of applied modules, local variables, and `map f`; and
  hints whose types are definitions (`Commutative _*_`, from `Algebra`).
- `Phantom.agda`: a module parameter that only becomes part of a symbol.
- `WithLists.agda`: the constructors of `List` in scope next to those of
  the hints.
- `ManualRecord.agda`: the manual path, with `vampire-problem` and
  `apply-proof`, for a hole inside a clause, with record fields, local
  variables and a local hypothesis.

Failing on purpose, with the error in their `-- expect-error:` line:

- `Fail.agda`: a non-theorem; Vampire finds no proof.
- `FailDep.agda`: a dependent sort (`Vec V n`), rejected before Vampire
  runs.
- `FailHoles.agda`: a step that isinglass cannot translate (a case split
  on ℕ, by Vampire's exhaustiveness axiom); `by-vampire` asks it for a
  proof without holes.
