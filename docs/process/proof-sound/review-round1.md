Reviewed commit: 440ae9c

# Implementation review, round 1: the soundness branch

**Verdict: changes needed**, in documentation only. The theorem is the right
one and it is proved: I found nothing wrong in any statement or proof, and
nothing that should not have been edited was edited. One sentence of the
module doc of `Sound.lean` is false (finding 1) and that file is the one the
owner will read, so I do not approve until it is corrected. Findings 2 to 4
are smaller wording corrections; 5 is optional. No Lean statement or proof
needs to change.

My scratch is in `docs/process/proof-sound/impl-review-scratch/`. All checks
ran on the working tree, whose `Linear/` is the commit's (`git status` shows
only untracked files under `docs/`). No tracked file was edited and no git
write was made.

## What I checked, and the result

### 1. The theorem

- `solve_sound : ∀ (fuel : Nat), Sound (solve fuel)`, no hypothesis.
  `#check (solve_sound : ∀ fuel : Nat, Linear.Simplex.Sound (Linear.Simplex.solve fuel))`
  is accepted (`Closure.lean`, output `Closure.out`).
- `Sound` is the structure of module `Linear.Simplex.Spec`; `solve` is the
  definition of module `Linear.Simplex.Solver.TwoPhase`.
- `git diff spec-review -- Linear/Simplex/Spec.lean` is empty, and so is the
  diff of `SpecTermination.lean`. `git diff port/two-phase --
  Linear/Simplex/Solver/TwoPhase.lean` is empty; `Types.lean` and `Test/` are
  also unchanged since `port/two-phase`.
- **What the statement is written with.** `#review_statement` follows the
  type of the theorem through every definition a reader would have to unfold
  (not through proofs). For `solve_sound`: 146 constants of the library, from
  `Spec` (15), `Types` (42), `Solver.TwoPhase` (54) and `Util` (35). **No
  definition of a proof file.** For `twoPhaseSimplex_error`: `Types`,
  `Solver.TwoPhase`, `Util` only.
- **The two conditional theorems** are written with three definitions of the
  proof files, all in their hypothesis: `Dict.Feasible`
  (`Proofs/Feasible.lean`), `Dict.WellFormed` (`Proofs/Dict.lean`) and `coeff`
  (`Proofs/LinearExpr.lean`). A reader of `terminates_of_simplexPivot` has to
  read those three; a reader of `solve_sound` does not. They drop out once the
  hypothesis is proved (point 5 below).
- **The kernel closure** (`#review_closure`, every constant each proof depends
  on):

  | Theorem | Constants | Axioms | `sorryAx`, `ofReduceBool`, `trustCompiler` | Opaque constants of the library |
  |---|---|---|---|---|
  | `solve_sound` | 8259 | `propext`, `Classical.choice`, `Quot.sound` | none | none |
  | `twoPhaseSimplex_error` | 7570 | the same three | none | none |
  | `terminates_of_simplexPivot` | 7598 | the same three | none | none |
  | `solve_correct_of_simplexPivot` | 8314 | the same three | none | none |

  `#print axioms` agrees for all four. The definitions of the proof files that
  occur inside the proofs (44 for `solve_sound`: `Dict.Sat`, `NonnegSolution`,
  `Represents`, `decode` and so on) are listed in `Closure.out`; none is in a
  statement, so none has to be trusted.
- Two observations about the reference branches, neither from this commit:
  `Types.lean` differs from `spec-review` (`Var` was `Int` there and is `Nat`
  now, and `SolverError` was added; commit 55682bd of the port), so the spec
  review read `Spec.lean` over integer ids; `Util.lean` differs from
  `port/two-phase` in one doc comment (0af62d2).

### 2. Statements

- **Inventory** (from the built modules, not the text): `PhaseTwo` 24
  theorems, `Sound` 15, `Termination` 4, `LinearExpr` 1 new. No `def`,
  `structure`, `abbrev` or `instance`; no `@[simp]` lemma. The only other
  constants are 9 matchers and 4 equation or proof lemmas that Lean generates
  (`Internal.out`), as the implementor's report says.
- **Against the agreed statements.** `Agreed.lean` is the agreed scratch
  (`review-scratch/Revision2.lean`: the plan with all of Revision 2) compiled
  without the three new modules; it dumps the type of each of its 43 theorems.
  `compare.py` sets them against the library's (`compare.out`): all 43 are in
  the library under the agreed names; **42 have the identical type**
  (pretty-printed text with binders, and hash). The one difference is
  `value_phase2ObjectiveRow_of_sat`, where `obj` is implicit; it is not a main
  theorem, the report says so, and the statement is otherwise the same.
  `foldr_induction` is the agreed statement word for word.
- Revision 2 is all there: the widened `hkeys` in the eight statements,
  `holds_of_feasiblePoint_phase2`, and `twoPhaseSimplex_keys` split off.
- The six fields of `Sound` have six named theorems, `twoPhaseSimplex_infeasible`,
  `_feasible`, `_objectives`, `_optimal`, `_keys`, `_unbounded`, and
  `solve_sound` is exactly those six through `solve_eq_some_iff`.

### 3. No cheating

- The commit touches, outside `docs/`: `Linear.lean` (+3 import lines),
  `LinearExpr.lean` (+21, one lemma after `foldr_eq_add_evalLinear`), and the
  three new files. Nothing else.
- **Clean build of an exported copy** (`git archive 440ae9c` into an empty
  directory outside the repository): `lake build` 58 jobs, `lake build Test`
  18 jobs, no error and no warning.
- Whole-word grep in `Linear/` and `Test/`: no `sorry`, `axiom`,
  `native_decide`, `unsafe`, `partial`, `admit`, `implemented_by`, `extern`,
  `opaque`.
- **Negative controls** (`Controls.lean`, exit 0). Each is a pair: the
  library's theorem closes the true statement, and `fail_if_success` confirms
  that it does not close a wrong one. The wrong ones: "infeasible" from a
  result that says feasible; optimal for another result's objective; optimal
  at another map's point; "unbounded" from an outcome that says optimal;
  `keys` against the problem with the objectives removed; `Sound` of a solver
  that always says "infeasible" from `solve_sound`; `Terminates solve` by
  `rfl` with fuel 0; `Terminates solve` from `terminates_of_simplexPivot` with
  no hypothesis; `Correct solve` from a hypothesis about one dictionary;
  `False` from `twoPhaseSimplex_error`. All ten are rejected.

### 5. Composition with termination

`Correct.lean` (written by `make_correct.py`) is `Bland.lean` of the
`proof/bland` scratch, verbatim except that it imports the whole library at
this commit, followed by

```lean
theorem solve_terminates : Terminates solve :=
  terminates_of_simplexPivot simplexPivot_terminates

theorem solve_correct : Correct solve :=
  solve_correct_of_simplexPivot simplexPivot_terminates
```

**It compiles**, with no name clash between `Bland.lean` and the library.
`#print axioms solve_correct`: `[propext, Classical.choice, Quot.sound]`; the
same for `solve_terminates`. The statement of `solve_correct` is written with
the spec files, the types, the solver and `Util` only: the three proof-file
definitions of point 1 are gone from it. I added `Sound` of the total solver,
`sound_totalByDoubling solve_correct`; it compiles with the same axioms.

This says the two pieces fit. It does not say `Bland.lean` is right: I did
not review it, and it is an untracked file that may change. The copy I used
has 820 lines, modified 11 December 03:01, SHA-256 beginning
`3c1f672834e956a8`.

### 6. Quality

Good. No bare `simp`, `simp_all` or `simpa`; no line over 100 characters in
the three files; every theorem has a doc comment that says what it is for;
the module docs follow the house form; the proofs are the scratch's, with the
11 bare `simp` calls replaced by named rewrites. The module doc of
`PhaseTwo.lean` explains `hkeys` and the objective variable well. The commit
is one commit where the plan staged four; I have no objection.

## Findings

### 1. `Sound.lean`: "`solve_sound 0` is a true statement about a solver that never answers" is false (medium, documentation)

Module doc, lines 36 to 37. `solve 0` does answer some problems: those it
decides without running the pivoting loop. `Controls.out`:

- fuel 0, no objective, `x1 + x2 ≤ 4`: "feasible", no objective results (no
  artificial variable, so phase one makes no run, and there is no objective);
- fuel 0, a constant constraint `0 ≤ -1`: "infeasible" (decided before
  `runPhaseOne`);
- fuel 0, one objective: no answer.

The theorem is unaffected: those answers are true and `solve_sound 0` covers
them. But the sentence tells the owner something that is not so, in the
paragraph that says what the theorem does not give. `stage-notes.md` (stage 3)
repeats it.

**Change.** Replace

> So this file says nothing about termination, and in particular `solve_sound 0`
> is a true statement about a solver that never answers.

with

> So this file says nothing about termination. With too little fuel the
> solver gives no answer, and the theorem is still true of it: with fuel 0,
> for example, it answers only the problems it can decide without pivoting,
> and `solve_sound 0` says only that those few answers are true.

### 2. `Sound.lean`: "a budget of `fuel` pivots per descent" is off by one (low, documentation)

Module doc, line 13. `simplexPivot 0` fails and each pivot uses one unit, so
`n` pivots need fuel `n + 1`, as the doc comment of `simplexPivot` says.
`Controls.out`: with fuel 1 a problem that is optimal at the start is
answered and one that needs one pivot is not; fuel 2 answers it.

**Change.** Replace "run with a budget of `fuel` pivots per descent" with
"run with the fuel `fuel`, which bounds the pivots of each run of the
pivoting loop (`n` pivots need fuel `n + 1`)".

### 3. "The only place where ... is unfolded" is not true of the library (low, documentation)

`Proofs/Fuel.lean` unfolds the same four functions for its monotonicity
lemmas (`unfold optimizeFeasibleSystem` at line 310, `optimizeOne` 323,
`optimizeAllObjectives` 333, `twoPhaseSimplex` 343). The sentences are true
of the soundness files only.

**Change.** Add "outside `Proofs/Fuel.lean`" in each place:

- `Sound.lean` line 91 and line 140: "This is the only place outside
  `Proofs/Fuel.lean` where `twoPhaseSimplex` is unfolded."
- `PhaseTwo.lean` line 105: "They are the only place outside
  `Proofs/Fuel.lean` where `optimizeFeasibleSystem` is unfolded."; line 373
  the same.
- `PhaseTwo.lean` lines 569 to 570: "These five statements are the only place
  outside `Proofs/Fuel.lean` where the two are unfolded."

### 4. `Termination.lean`: phase one does not always make a run (low, documentation)

Module doc, the bullet at lines 61 to 68: "each phase makes one run of `simplexPivot` ...
There is one run for phase one and one per objective". Phase one makes no run
when no artificial variable is needed or when a constant constraint cannot
hold (finding 1's examples answer with fuel 0 for that reason). The theorem
cited, `exists_dict_findFeasibleSolutionReserving_ok`, is right as stated: it
gives a dictionary such that phase one answers whenever a run on it would.

**Change.** Replace the bullet with

> * For termination, each phase comes with a feasible dictionary that has its
>   objective row and is fixed before the fuel is chosen, and the phase
>   answers with every fuel with which `simplexPivot` answers on that
>   dictionary (`exists_dict_findFeasibleSolutionReserving_ok`,
>   `exists_dict_optimizeFeasibleSystem_ok`). Phase two makes exactly that
>   run; phase one makes it when it needs artificial variables and otherwise
>   answers without pivoting. The hypothesis gives each dictionary a fuel.
>   There is one for phase one and one per objective; the largest of their
>   fuels serves all of them (`exists_fuel_forall_mem`), because more fuel
>   keeps an answer (the `_eq_ok_of_le` lemmas of `Proofs/Fuel.lean`).

### 5. Two sentences a sceptical reader would want (optional)

Neither is an error; both come out of point 1 above.

- `Sound.lean`, after the first paragraph of the module doc: "The statement
  is written with `Spec.lean`, `Types.lean` and the solver only. No
  definition of a proof file occurs in it, so a reader who agrees with
  `Spec.lean` needs to trust nothing else that this development defines."
- `Termination.lean`, at the end of "What is not proved": "The hypothesis is
  written with three definitions of the proof files: `Dict.Feasible`
  (`Proofs/Feasible.lean`), `Dict.WellFormed` (`Proofs/Dict.lean`) and `coeff`
  (`Proofs/LinearExpr.lean`). A reader of the two conditional theorems has to
  read those; they leave the statement when the hypothesis is proved."

## Otherwise, on the module doc of `Sound.lean` (brief point 4)

With findings 1 and 2 corrected it says plainly and truthfully what the brief
asks: soundness for every amount of fuel and every input, with no hypothesis;
the four kinds of answer in words; that `none` is always allowed and so
nothing is claimed about an answer being given; that the solver never reaches
an "impossible" state; that termination is conditional on `simplexPivot`
stopping, "which is not proved yet"; and what `Sound` itself leaves out. The
module doc of `Termination.lean` is equally clear that `Terminates solve` and
`Correct solve` "are not theorems here". Both will need one sentence changed
when `proof/bland` lands.

## Not done

- I did not review `Bland.lean` (point 5 is composition only).
- I did not re-read `impl-check/` or `axioms.out` line by line; my own closure
  walk and statement comparison replace them. `axioms.out` has 48 entries, 47
  with the three standard axioms and one with `propext` alone.
- `review-scratch/SolveCorrect.lean` appeared during this review and is not
  mine; I did not read or use it.
