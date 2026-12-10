Reviewed commit: b6dd822

Verdict: agree

Nothing is wrong. `SpecTermination.lean` is as agreed and
`SpecTerminationSanity.lean` is what I intended.

## `SpecTermination.lean`

Against the version I reviewed in round 1:

- `FueledSolver`, `Terminates`, `FuelMonotone` and the three fields of
  `Correct` are unchanged.
- `Correct` has the "Not claimed" paragraph, word for word (finding 3).
- The header's last sentence is replaced by the agreed text, rewrapped
  (finding 4), followed by one paragraph naming the end result and the step
  (finding 1).
- `TotalSolver` and `TotalSolver.toSolver` are at the end, as proposed
  (finding 1).

## `SpecTerminationSanity.lean`

`diff scratch/Facts.lean Linear/Simplex/SpecTerminationSanity.lean` shows only
what the report lists: a new header, the namespace, reworded section comments,
six added one-line doc comments, `TotalSolver` and `toSolver` removed because
the spec now has them, `#eval` turned into `#guard`, and the `#print axioms`
lines removed. Every theorem has its statement and proof unchanged.

The three decisions the implementor flagged are right.

- The end-result sentence as its own last paragraph of the header: right.
- The finding 4 text rewrapped: the words are mine.
- `#guard` in place of `#eval`: better than what I wrote. It is silent and it
  fails the build on a wrong result. I checked that it does: the `firstFrom`
  guard with `== 7` is rejected with "did not evaluate to `true`".

One remark, no change needed. The header says each field of `Correct` rejects
a solver the other two accept. For `monotone` that solver is built from a
correct one (`evenOnly_sound_terminates_not_monotone` takes `Correct solve` as
a hypothesis), and the theorem's statement says so.

## Checks I ran

- This worktree, `Var = Int`: `lake build` succeeds; both files compile with no
  output. No `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or
  `partial` in either.
- `#print axioms` on ten theorems of the sanity file: standard axioms only.
- `Var = Nat`: both files, unchanged, build in a copy of `port/two-phase`
  (cb16cfc).
- In that copy, the committed sanity file and `solve_fuelMonotone` from
  `scratch/Port.lean` give the two planned final theorems
  (`twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`) from exactly
  two hypotheses, `∀ fuel, Sound (solve fuel)` and `Terminates solve`. So the
  lifted file serves the purpose finding 1 gave it.
