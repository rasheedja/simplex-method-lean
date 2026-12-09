# Plan review, round 2

**Verdict: changes needed** — two small edits, both to step 0. Everything else
in revision 2 is as agreed. If points 1 and 2 are applied as written below I
agree with the plan and do not need another round.

Evidence is in `docs/process/port-algorithm/scratch/Round2Probe.lean` (output
in `Round2Probe.out`; the two errors in it are the two expected failures
described under "Your question" and point 2).

## Your question: does `scoped` break the lawfulness resolution?

No. With the three instances declared `scoped instance` inside
`namespace Linear.Simplex`:

- both `inferInstance` examples (`TransCmp` and `LawfulEqCmp` on
  `ConstraintKey`) still resolve;
- outside the namespace `#synth Ord Rat` fails, so nothing leaks to a user who
  has not opened it;
- a definition whose type mentions the order
  (`Std.TreeMap ConstraintKey Nat`) still evaluates outside the namespace, and
  a `TreeMap` lemma at that key closes by `simp` both without opening the
  namespace and with it open. Proof files are not affected either way.

One consequence to accept knowingly: anyone who writes `open Linear.Simplex`
gets the `Ord Rat` instance. The association-list fallback is not needed.

## 1. Step 0 does not give B `simplifySystem` or `tableauInDictionaryForm`

**Evidence.** `TwoPhase.hs` calls `simplifySystem` at lines 108 and 228 and
`tableauInDictionaryForm` at line 252, all on the path of
`findFeasibleSolutionReserving`. Revision 2's step 0 block (plan lines 127 to
151) ends at `isMax`; `simplifySystem` has its own section headed
"(implementor A)" and is not in step 0, and `tableauInDictionaryForm` is not
mentioned outside the tests. Revision 1 listed both signatures; revision 2
dropped them. B now works in a separate worktree from the step 0 commit, so B
cannot compile `runPhaseOne` or run a single whole-result test until the
rebase onto A's final commit, which is after B is supposed to have verified
its work.

**Change.** Put all of `Util.lean`'s library code in step 0: the shared
definitions, the three scoped instances, `simplifySystem` with its helper
types and functions, and `tableauInDictionaryForm`. It is about 150 lines.
A's work after step 0 is then `Test/Util.lean` and its provenance files.
Restore the two signatures in the plan:

```lean
def simplifySystem (constraints : List PolyConstraint) : List PolyConstraint
def tableauInDictionaryForm (t : Tableau) : Dict
```

Since B's results then depend on untested step 0 code, step 0 should include
the one `#guard` for the `[LEQ l r, GEQ l r, LEQ l r]` corner and one for
`tableauInDictionaryForm`, with the rest of A's tests following.

## 2. `Test/Support.lean` also needs `BEq` for `SolverError` and `Except`

**Evidence.** Every solver function returns `Except SolverError _`, so every
`#guard` on a result compares `Except` values, and the fuel test compares
against `.error .outOfFuel`. Core has no `BEq (Except ε α)`:
`#synth BEq (Except SolverError Nat)` fails (`Round2Probe.out`, line 186).
With `deriving instance BEq for SolverError` and
`deriving instance BEq for Except` both `#guard`s in the probe pass. The plan
says "`deriving instance BEq` for the result types", which an implementor
would read as the types in `Types.lean`. If A leaves these out, B has to
derive them in `Test/TwoPhase.lean`, which is the duplicate-instance problem
again if A adds them later.

**Change.** In the step 0 description, list the instances explicitly: the
result types, `SolverError` and `Except`.

## Notes that need no reply

These are corrections and small tightenings. None blocks the work.

- **The shared definitions compile verbatim**, including the auto-bound
  `α β cmp`, provided `Util.lean` imports `Std.Data.TreeSet`; `Types.lean`
  imports only `Std.Data.TreeMap` (probe line 2).
- **My mistake in round 1:** "the four `apply*To*` functions" is wrong. Six
  exported functions match: `applyTransformToObjective`,
  `applyTransformToConstraints`, `applyShiftToObjective`,
  `applyShiftToConstraint`, `applySplitToObjective`,
  `applySplitToConstraint`. The coverage list should name all six.
- **The verification grep will give false hits.** A plain `grep try` matches
  `entry`, and the banned words appear in comments (a doc comment explaining
  why `mergeWith` is avoided, "partial" in prose). Use whole-word matching
  (`grep -nw`) and have the reports list any remaining hits with a reason.
- **`docs/process/<branch>/`** is ambiguous for branch names containing a
  slash. Name the folders: `docs/process/port-algorithm/` and
  `docs/process/port-two-phase/`.
- **The fuel test's n can come from the Haskell**, keeping the rule that
  expected values are not reasoned out. Under a stdout logger `simplexPivot`
  prints one Info line per pivot and finishes with "pivot k: no positive
  objective coefficient left" (lines 766 to 770). That k is exactly the fuel
  the Lean call needs: fuel k succeeds and fuel k - 1 gives `.outOfFuel`.
- **Six shared helpers have a signature but no body** (`minimumBy`,
  `mapAccumL`, `mapAccumLM`, `signum`, `keysSet`, `unions`). One owner writes
  them, so they cannot diverge, but the Bland proofs will unfold `minimumBy`.
  Fixing it to the probe's definition would settle "first minimum wins" in
  the plan rather than in A's head
  (`scratch/ExceptProbe.lean` section d):
  `| [] => none | x :: xs => some (xs.foldl (fun best y => if lt y best then y else best) x)`.
- **The pin holds.** `hs-fix` is now at `4acd749`, a test-only commit on top
  of `7e29aee`; `git diff 7e29aee HEAD -- src` is empty, and the spec lines
  the plan cites (186, 212, 238, 619, 917) are unchanged because the new test
  is inserted after line 996.
