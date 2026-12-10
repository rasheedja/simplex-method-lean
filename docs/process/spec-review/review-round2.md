Reviewed commit: 9093a20

Verdict: agree

Nothing is wrong. `Spec.lean` changed only as agreed, and `SpecSanity.lean` is
what I intended.

## `Spec.lean`

`git diff bb417a2 9093a20 -- Linear/Simplex/Spec.lean` contains these changes
and nothing else:

- the `keys` field, after `optimal`, character for character as in
  `scratch/Proposed.lean`;
- the doc comments of `Feasible`, `Solver` and `Sound`, word for word as
  proposed;
- one sentence in the header pointing to `SpecSanity.lean`.

No definition other than `Sound` changed. `Types.lean` is untouched.

## `SpecSanity.lean`

`diff scratch/Sanity.lean Linear/Simplex/SpecSanity.lean` shows four
differences: a new header, the namespace, the `#print axioms` lines removed,
and the junk-solver section inserted. Every theorem and example of mine is
there with its statement and proof unchanged.

The implementor asked me to check five decisions. All five are right.

- `SoundExceptKeys` with `sound_iff_soundExceptKeys_and_keys`: keep. It is the
  honest way to say "every field but `keys` accepts the junk solver". The copy
  cannot drift unnoticed: the proof of the iff builds `Sound` from six fields
  by position, so adding, removing or reordering a field of `Sound` stops the
  file from compiling.
- `junkSolver_not_sound` in place of `junkSolver_not_soundWithKeys`: right.
- Namespace `Linear.Simplex.SpecSanity`: right, it keeps the helper
  definitions out of `Linear.Simplex`.
- No `#print axioms` in the file: right. I ran them from a scratch file on the
  three new theorems and on `feasiblePlain_of_feasible`: standard axioms only.
- One `evalLinear_empty` in place of two: right.

The new header tells a reader who is not a Lean expert how to read the file
(statements, not proofs; `¬ Sound s` means rejected). That is better than what
I wrote.

## Builds

- This worktree, `Var = Int`: `Spec.lean` and `SpecSanity.lean` each compile
  with no output. No `sorry`, `axiom`, `native_decide`, `implemented_by` or
  `unsafe` in either file.
- `Var = Nat`: the identical `SpecSanity.lean` is on `port/two-phase`
  (cb16cfc), where `Var` is `Nat`. I built a copy of that branch; it compiles
  there too.
