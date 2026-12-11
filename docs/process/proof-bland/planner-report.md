# Planner report: termination of `simplexPivot` under Bland's rule

**Status: done.** `simplexPivot_terminates` is proved, in kernel-checked
scratch, with the statement of the brief. Every lemma is proved; none is open.
`plan.md` is therefore a conversion brief. This report replaces
`planner-report-interim.md`.

```lean
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r
```

No tracked file was edited and no git write was made. Everything written is
under `docs/process/proof-bland/`.

## What exists

| File | What it is |
| --- | --- |
| `plan.md` | The plan: definitions, all 44 statements, staging in four commits |
| `scratch/Bland.lean` (820 lines) | The whole proof |
| `scratch/Sanity.lean`, `scratch/sanity-results.txt` | The evaluation done before proving |
| `scratch/plan.md.in`, `scratch/gen_plan.py` | Source of `plan.md`; the script copies the statements from `Bland.lean` |
| `scratch/README.md` | How to build each |

## How the proof was checked

- `scratch/Bland.lean` compiles with no error and no warning, has no `sorry`,
  and `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for
  `simplexPivot_terminates` and three theorems it rests on.
- It compiles on two bases: this worktree (97e9b3a), and the stack tip
  (`proof/phase-one`, d0c1c82) with `import Linear`, so against every library
  file merged so far. No name clashes with those files, nor with the names I
  could find in the `proof/sound` worktree.
- Its last `example` has, word for word, the type `proof/sound` takes as the
  hypothesis of `solve_correct_of_simplexPivot`
  (`lean-sound/docs/process/proof-sound/review-scratch/OnMerged.lean`). I did
  not compile the composition itself: that theorem is not in a library yet.
- The final statement mentions no new definition, so the six definitions of
  the proof are not something a reader of the result has to trust.

## What I found

**No cycle, and no gap between this solver's rule and Bland's.** Before
proving, `Sanity.lean` traced the loop:

| Runs | Count | Most pivots | Bases repeated | Out of fuel or "impossible" | Trace differs from `simplexPivot` |
| --- | --- | --- | --- | --- | --- |
| Chvátal, Beale, Kuhn: every renumbering of the 7 variables, `z` first, middle, last | 45,360 | 7 | 0 | 0 | 0 |
| Random degenerate feasible dictionaries, up to 6 rows by 8 columns, random numbering, explicit zero keys | 14,000 | 16 | 0 | 0 | 0 |

About two thirds of the pivots were degenerate. The three places the brief
names do not disturb the argument, and the proof shows where each is used:

- The objective row being an ordinary row costs one step: `r ≠ z`, from
  `c*_r ≠ 0` and `WellFormed`.
- The `constant ≥ 0` filter is vacuous under `Feasible`.
- Absent and zero coefficients are not told apart anywhere except in the
  counting step, which reads keys.

**The library was enough.** The brief's list of what Bland would need was
right. One thing was missing: that the entering selection picks the *least*
passing key (the library had "passes" and "none passes"). It is three lines
from `TreeMap.minKey?_eq_some_iff_mem_and_forall`.

## The proof, and where it departs from the brief's sketch

Seven parts; `plan.md` has the argument in full.

| Part | Content | Scratch lines |
| --- | --- | --- |
| 0 | Four general lemmas: least selected key; two signs of a product; a positive value has a positive term | 54 |
| 1 | `Dict.direction`, Bland's identity | 73 |
| 2 | `PivotStep`: one iteration and what it gives | 128 |
| 3 | `IsRun`: invariants along a run | 108 |
| 4 | No basis occurs twice | 134 |
| 5 | Counting: `Dict.VarsBelow`, `basisCode`, pigeonhole | 139 |
| 6 | Out of fuel means `fuel` pivots; the theorem | 84 |

Departures from the textbook argument as the brief sketches it, each made to
shorten the Lean:

- **Two points, not an identity in `y`.** The identity comes from evaluating
  the objective equation of the second dictionary at the basic solution of
  the first and at its ray point at 1, and subtracting. No polynomial
  identity, no coefficient comparison.
- **"Largest entering variable" instead of "largest fickle variable".** That
  it also leaves, and that the variable `r` the identity produces enters
  somewhere, both follow from two small lemmas: a basic variable stays basic
  until it leaves, a non-basic one stays out until it enters.
- **No wrap-around.** The cycle is stated from position 0 and a run is
  shifted, so "from `q` to the end, then from the start to `p`" needs no case
  split on which of `p`, `q` comes first.
- **"The basic solution does not move" instead of "all fickle variables are
  0".** Equal bases and solutions give equal basic solutions at the two ends;
  a monotone objective value makes every step degenerate; a degenerate step
  does not move the basic solution. The two constants the ratio test needs
  are then read off it.
- **Bases as numbers below `2 ^ N`**, not a hand-written list of subsets.

A by-product: `simplexPivot_terminates_of_varsBelow`, which names enough fuel,
`2 ^ N` for `N` above every variable of the dictionary.

## Decisions and why

- **The run is three sequences** `D`, `E`, `L` indexed by position
  (`IsRun`), not the closure of a step relation. Bland's argument is about
  positions. `PivotStep` is a `Prop` over the solver's own functions, so
  there is no second copy of the loop to keep faithful; the bridge is
  `exists_isRun_of_outOfFuel`, proved from the four conditional equations of
  `Proofs/Fuel.lean`.
- **`Dict.VarsBelow` is about keys**, because the existing "a pivot
  introduces no variable" lemmas are.
- **Shared files get four lemmas only**, in three named sections
  (`MapLemmas.lean`, `LinearExpr.lean`). `Dict.lean`, `Feasible.lean`,
  `Pivot.lean`, `SimplexPivot.lean` and `Fuel.lean` are not edited.
- **Two new files**, `Proofs/Bland.lean` and
  `Proofs/SimplexPivotTermination.lean`. The name `Proofs/Termination.lean`
  is taken by `proof/sound`.
- **No Mathlib.** It was not needed and I see nothing it would now buy.
  `Finset` and `nlinarith` would have saved perhaps 100 scratch lines
  (the counting step and two sign lemmas).

## What was awkward

- `omega` ignores a hypothesis whose type is written with `Var`
  (`E p ≠ E q`, `e ≤ v`), although `Var` is `Nat`. Facts about variables are
  closed with named `Nat` lemmas. The plan records this as a rule.
- `grind` does not decide the sign of a product on `Rat`; hence the two sign
  lemmas.
- `if_pos` and `if_neg` are deprecated in 4.36 in favour of `ite_eq_left` and
  `ite_eq_right`, and warn.

None of these touched the mathematics. Parts 3 to 6 compiled after one round
of fixes, all of the three kinds above.

## Open questions

For the plan reviewer; they are also at the end of `plan.md`.

1. Should `Dict.direction` and the identity live in `Proofs/Dict.lean`
   rather than `Bland.lean`? They are general. I kept them out to leave a
   shared file alone.
2. Keep `simplexPivot_terminates_of_varsBelow` as a stated result, or make it
   a step and mark `Dict.VarsBelow` internal?
3. One new file or two?

## What remains

- **Rebase.** The worktree is on `proof/simplify-system`; the tip is further
  on. The scratch compiles on both, so I expect no trouble.
- **Conversion to the library**: four commits, about 930 library lines by my
  estimate (60, 310, 270, 290). It is restyling and splitting, with no proof
  left to find. The one long proof is `IsRun.basis_ne`, about 115 lines.
- **Review.** Nobody but me has read the proof. The kernel has checked it,
  so what a reviewer can still find is in the definitions and the staging,
  not in the truth of the theorem.
- **Not this branch:** applying the theorem. `proof/sound` does that with
  `solve_correct_of_simplexPivot`.
