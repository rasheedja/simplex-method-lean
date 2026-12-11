# Brief: plan (and prove as far as you can) termination of `simplexPivot` under Bland's rule

You are the planner for branch `proof/bland` (worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland`, on
`proof/simplify-system`) of a verified Lean 4 port of a Haskell two-phase
simplex solver. This is the last and hardest piece of the project. Soundness
is proved (partly in library files, partly in kernel-checked scratch being
converted now), and total correctness has been reduced, in checked Lean, to
one statement:

```lean
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r
```

Nobody has proved it. Your job is to find the proof, write as much of it as
you can as kernel-checked scratch, and write the plan another agent will
implement from. If you can prove all of it in scratch, do; the plan is then a
conversion brief. If you cannot, the plan must say exactly which lemmas are
proved, which are stated and open, and what you tried.

## The code and what exists

`Linear/Simplex/Solver/TwoPhase.lean`: `pivot` and its helpers, and
`simplexPivot` with `simplexPivot.ratioTest`. The rule is Bland's: the
entering variable is the least key of the objective row with a positive
coefficient (`(row.filter (· > 0)).minKey?`); the leaving variable is the
least basic variable among the rows of minimum ratio (lexicographic minimum
of `(ratio, basicVar)`), over the rows other than the objective's that have a
negative coefficient at the entering variable and a non-negative constant.
Arithmetic is exact (`Rat`). Fuel: `simplexPivot 0` is `.error .outOfFuel`;
n pivots need fuel n + 1.

The library under `Linear/Simplex/Proofs/` (read the module docs):
- `Dict.lean`: `Dict.Sat`, `Dict.WellFormed`, `Dict.extend`; a well-formed
  dictionary is determined by its basis and its solutions
  (`Dict.extend_eq_of_sat_iff`, `Dict.row_eq_of_sat_iff`: rows equal **as
  coefficient functions**, not as maps, so count bases, not dictionaries);
  `Dict.extend_single_of_getElem?_eq_some`, `DictValue.value_add_mul`.
- `Pivot.lean`: `pivot_sat_iff_of_wellFormed` (solutions preserved, for
  **every** assignment, no sign condition: Bland's argument evaluates the
  equations at an infeasible point), `pivot_wellFormed`, lookups in the
  result, `coeff_pivotEnteringRow`, `coeff_substitute`, the constants,
  `mem_pivotEnteringRow`, `mem_substitute` (a pivot introduces no variable).
- `Feasible.lean`, `SimplexPivot.lean`: `Dict.Feasible`; `mem_ratios`;
  `ratioTest_eq_some` (including the tie-break: the leaving variable is the
  least among equal ratios) and `ratioTest_eq_none`; one step keeps
  `Feasible`, keeps the solutions, keeps `z` basic, and does not decrease the
  objective constant; `simplexPivot_error` (on a feasible dictionary with its
  objective row the only error is out of fuel).
- `Fuel.lean`: `simplexPivot_zero`, `simplexPivot_succ` and its four
  conditional equations; `simplexPivot_eq_ok_of_le` (more fuel keeps an
  answer).
- `LinearExpr.lean`, `MapLemmas.lean`, `ExceptLemmas.lean`: the toolkit.

Earlier analysis, on this branch under `docs/process/`:
`termination-spec/review-round1.md` ("Provability": the three parts of the
argument as that reviewer saw them: invariants, Bland's no-repeat argument,
finiteness by counting candidate bases; core has
`List.Nodup.length_le_of_subset` but no `List.sublists`);
`proof-pivot/plan-review-round1.md` points 7 and 11 (what Bland needs from the
dictionary lemmas, and "termination has to count bases");
`proof-simplex-pivot/plan-review-round1.md` point 4 (ties).

## The mathematics

The standard argument (Bland 1977; Chvátal, *Linear Programming*, ch. 3):
suppose a run never stops. There are finitely many bases, so some basis
repeats and the run cycles; all pivots in a cycle are degenerate (the
objective constant does not change), so the basic solution is the same
throughout. Call a variable fickle if it enters or leaves during the cycle;
let `t` be the largest fickle variable. Take the dictionary `D` where `t`
leaves (with entering variable `s`) and the dictionary `D*` where `t` enters.
Compare the two objective rows on the solution obtained by setting the
entering variable `s` of `D` to an arbitrary `y` and the other non-basic
variables of `D` to 0: an identity in `y` follows, whose coefficient
comparison yields a variable `r` in the basis of `D`, fickle, with
`c*_r · a_rs < 0`; `r ≠ t`, `r < t`, `r` is not a candidate to enter in `D*`
so `c*_r ≤ 0`, hence `a_rs > 0`... leading to a contradiction with `t` being
chosen to leave in `D` rather than `r` (least index among ties, all ratios 0
on fickle rows). Work out the version that fits **this** solver's sign
conventions (rows are `x_b = constant + Σ coeff · x_j`; a row limits the
entering variable when its coefficient is negative; the objective row is an
ordinary row keyed by `z`, maximised).

You will need to choose how to formalise "the run": the solver is a
fuel-indexed recursion, not a sequence. Options include: a relation
`Step z d d'` (one loop iteration that pivots) with the run as its reflexive
transitive closure; a measure argument (no basis repeats along a run, the
bases are subsets of a fixed finite set, so the run length is bounded, so
enough fuel exists); or strong induction on a bound. The statement to reach
asks only for the existence of fuel. Choose what makes the cycle argument
least painful, and say why.

## Constraints

- Lean 4.36.0, core and `Std` only so far; no Mathlib in the project. The
  owner has allowed adding Mathlib if a proof is impractical without it, but
  it is a heavy dependency for a library meant to stay light. Do the work
  without it. If at some point Mathlib would save a large amount of work
  (finite sets, `linarith`), finish what you can and say in your report
  exactly what it would buy; do not add it.
- No `sorry` in anything you present as proved. Stated-but-open lemmas go in
  a separate scratch file that is clearly marked, with `sorry`, so the proved
  part stays checkable on its own.
- `nix develop -c lake build` first, then `nix develop -c lake env lean <file>`.
  Scratch under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/scratch/`. No edits to tracked files; no git writes.
- Sanity first: before proving, evaluate. Run `simplexPivot` on the classical
  cycling examples (Chvátal's, Beale's, Kuhn's; the port's reviewers used
  them) and confirm the bases along the run are distinct, so you know the
  claim you are proving is true of this code and not only of the textbook
  rule.
- If you find a dictionary on which the solver really does cycle, or a gap
  between this solver's rule and Bland's that breaks the argument (for
  example in how the objective row, the `constant ≥ 0` filter, or absent
  versus zero coefficients are handled), stop and report that first, with the
  input.

## What to produce

1. Scratch files with the development, proved as far as you can take it.
2. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/plan.md`: intention; the definitions, fixed exactly, with reasons;
   every lemma with its exact Lean statement (copied from scratch by script
   so none is truncated) and whether it is proved or open; the route; staging
   as commits of at most about 500 library lines with what each needs; shared
   file rules (other branches are also adding to `LinearExpr.lean`,
   `MapLemmas.lean`, `Dict.lean`, `Feasible.lean`: add to shared files only
   what is general, in named sections, and list it); rules (as the other
   proof branches); out of scope; verification; report.
3. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/planner-report.md`: what you found, what is proved and what is not,
   decisions and why, open questions, and an honest estimate of what remains.

Take the time this needs. Then stop.
