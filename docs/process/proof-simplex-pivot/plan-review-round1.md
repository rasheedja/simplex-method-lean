# Plan review, round 1: `proof/simplex-pivot`

**Verdict: changes needed.**

Every statement of items 1 to 5 is true as written, and I proved all of them
with the plan's two definitions verbatim. The changes are about what the phase
branches will cite, not about truth:

| # | Kind | Point |
|---|---|---|
| 1 | should | `Dict.Feasible` should not include `objective_mem`: with it, the dictionary phase one returns when there are no artificial variables is not `Feasible` |
| 2 | none | `Dict.FeasiblePoint` is right; one thing the phase branches must know about it |
| 3 | none | Both start dictionaries are `Feasible`, and so is every dictionary in between |
| 4 | none | Truth: items 1 to 5 hold as written |
| 5 | should | Coverage: `Feasible` under any pivot, which `removeBasic` needs and item 2 is an instance of |
| 6 | should | Coverage: state item 4 as separate lemmas with the hypotheses each needs; name the arithmetic and give it a home |
| 7 | none | Coverage: what the phase branches do not need from here |
| 8 | minor | Scope: item 4 goes in `Feasible.lean`, not a third file; the loop-level "objective constant" bullet has no consumer |

## Evidence

In `docs/process/proof-simplex-pivot/scratch/`, run from the worktree root with
`nix develop -c lake env lean <file>`. The library is at a8aea84; `lake build`
succeeds there.

| File | Contents | Result |
|---|---|---|
| `Plan.lean` | the plan's definitions verbatim; items 1 to 5; the lemmas of points 5 and 6 | no errors, no warnings; 5 `#print axioms` lines, standard axioms only |
| `PlanB.lean` | the same development with `Feasible` as point 1 proposes | the same |
| `StartDicts.lean` | the solver's pipeline with `Feasible` checked on every dictionary, on test problems | `mismatches := 0`, `violations := []`, twice |
| `gen_startdicts.py` | the generator of `StartDicts.lean` | needs `lake build Test` first |

`Plan.lean` and `PlanB.lean` are in scratch style (bare `simp`, `grind` used
freely). `NextStep.lean` from the pivot review still compiles at this commit;
`Plan.lean` replaces it and adds what it took as a hypothesis (the ratio
test's minimality, with the solver's order) and what it left out (the error
case, the `none` case of the loop, the packaged theorems).

Nothing tracked was edited and no git writes were made.

---

## Definitions

### 1. should: drop `objective_mem` from `Dict.Feasible`

**Evidence.** `runPhaseOne` returns, when there are no artificial variables,
the dictionary `systemWithBasicVarsAsDictionary` with no objective row
(`TwoPhase.lean:321-328`); `objectiveVar` is a fresh id that is not a key. That
dictionary is `FeasibleSystem.dict`, the one phase two inserts its objective
row into (`:441`). With the plan's definition it is not `Feasible objectiveVar`,
because `z ∈ dict` fails. In `StartDicts.lean`, 60 of the 123 dictionaries
phase one returned have no objective row.

So the phase branches would need a second predicate ("well formed, and every
row other than `z`'s has a non-negative constant") for three things:

- the postcondition of phase one, which has to cover both cases;
- the hypothesis of "inserting an objective row gives a `Feasible`
  dictionary", for the phase-two start;
- `Sound.feasible` when there are no objectives: the basic solution of the
  returned dictionary is a feasible point, which is item 4's first claim on a
  dictionary without an objective row.

That second predicate is `Feasible` without `objective_mem`.

The loop does not need the field in `Feasible`. A run that answers `.ok _`
started with an objective row: without one, a run with fuel reports
"impossible" and a run without fuel reports `.outOfFuel`
(`exists_objectiveRow_of_simplexPivot_eq_ok`, `PlanB.lean:230`). `PlanB.lean`
is the whole development with the smaller definition. Everything goes through,
and the only statement that changes is `simplexPivot_error`, which takes
`z ∈ d` as a hypothesis (`PlanB.lean:299`). `simplexPivot_optimal` and
`simplexPivot_unbounded` are unchanged (`:388`, `:399`). The basic solution of
a dictionary with no objective row is then a `FeasiblePoint` by the same lemma
as for any other (`:428`).

**Change.** Replace `plan.md:20-27` by

```lean
/-- Well formed, and every row other than the row of `z` has a non-negative
constant. Whether `z` has a row is not part of it: the dictionary phase one
returns has none when there are no artificial variables. -/
structure Dict.Feasible (z : Var) (dict : Dict) : Prop where
  wellFormed : dict.WellFormed
  constant_nonneg : ∀ (var : Var) (row : DictValue), dict[var]? = some row → var ≠ z →
    0 ≤ row.constant
```

and in item 5 state the third theorem as

```lean
theorem simplexPivot_error (hf : d.Feasible z) (hz : z ∈ d)
    (h : simplexPivot fuel z d = .error err) : err = .outOfFuel
```

Item 2 already takes `d[z]? = some rowz` and already concludes
`d'[z]? = some rowz'`; drop "(in particular `z` is still basic)" from its
second bullet. Items 3 to 5 need no other change.

### 2. `Dict.FeasiblePoint` is right

**Evidence.** The sign condition "every variable other than `z`" fits both
phases. The dictionary's variables are transformed decision variables, slack
variables and artificial variables, all non-negative, and `z`, whose value is
the objective value. I proved items 4 and 5 with it as written.

The condition also covers variables the dictionary does not mention. That is
harmless, and the phase branches should know how it is paid for:

- The points this branch *produces* (the basic solution, the ray) are 0 or
  `t ≥ 0` at every non-basic variable, so they meet it with no work.
- The points this branch *consumes* (`∀ y, FeasiblePoint z d y → …` in
  `simplexPivot_optimal`) must be non-negative everywhere. A phase proof that
  starts from a feasible point of the caller's problem has to set every
  variable foreign to the dictionary to 0 first. A row reads only the
  variables with a nonzero coefficient (`DictValue.value_congr`), so this
  changes no equation.

Dot notation works: `d.Feasible z` and `d.FeasiblePoint z x` elaborate for
`d : Dict` (`Plan.lean:38`), with the limitation `Proofs/Dict.lean` documents
for the result of a map operation.

**Change.** None to the definition. Add after it: "A point handed to these
theorems must be non-negative at every variable other than `z`, including
variables the dictionary does not mention; set those to 0."

### 3. Both start dictionaries are `Feasible`, and every dictionary in between

**Evidence, by reading.**

- *Phase-one start* (`TwoPhase.lean:332`). A row keeps its slack variable as
  basic only when `¬(r ≠ 0 ∧ signum c ≠ signum r)` (`:262-265`), and then its
  constant `r / c` is non-negative: this is `div_nonneg_of_signum_eq`
  (`MapLemmas.lean:608`), already in the library for this purpose. Every other
  row is keyed by an artificial variable with coefficient 1 if `r ≥ 0` and -1
  otherwise (`:241`), so its constant is `|r|`. The objective row is inserted
  under a fresh id. `WellFormed`: as in the pivot plan review, point 8.
- *Between the phases.* `removeBasic` pivots only on a row with constant 0
  (`:186-187`), on a coefficient of either sign (`:190`). Such a pivot changes
  no constant (point 5). Erasing a row (`:192`) and removing keys from rows
  (`:204-205`) change no constant either.
- *Phase-two start* (`:441`). The constants of the rows other than `z`'s are
  those of the returned dictionary; `z` is inserted, over the stale phase-one
  objective row if there is one.

**Evidence, by running.** `StartDicts.lean` copies the solver's pipeline with
a test of the plan's `Feasible` added, and compares each result with the real
`twoPhaseSimplex`.

| | Test file (137 cases) | Extra (8 cases) |
|---|---|---|
| results differing from the real solver | 0 | 0 |
| phase-one starts / phase-two starts checked | 70 / 129 | 8 / 11 |
| dictionaries checked for `Feasible` in all (starts, before and after every pivot, after every erased row, every result of `simplexPivot`) | 904 | 104 |
| phase-one results with / without an objective row | 55 / 60 | 8 / 0 |
| phase-one runs that answered "unbounded" | 0 | 0 |
| violations | none | none |

The 60 without an objective row were checked without "`z` is basic". This is
a test, not a proof; `removeBasic`'s pivot ran twice in all.

**Does `Feasible` need more for the loop invariant?** No. The invariant is
`Feasible` plus "`z` has a row", and one step keeps both (`step`,
`Plan.lean:203`).

**Change.** None.

---

## Truth

### 4. Items 1 to 5 hold as written

**Evidence.** `Plan.lean`, with `plan.md:19-33` verbatim:

| Item | Theorem | Line |
|---|---|---|
| 1 ratio test, `some` | `ratioTest_eq_some`: `l ≠ z`, the row, `coeff < 0`, `0 ≤ constant`, minimality, all with `coeff` | 118 |
| 1 ratio test, `none` | `ratioTest_eq_none` | 141 |
| 1 the order | `ratioLt_irrefl`, `ratioLt_trans`, then `minimumBy_not_lt` | 71, 76 |
| 2 one step, four bullets | `step` | 203 |
| 3 loop, `some` and the objective constant | `simplexPivot_some` | 237 |
| 3 loop, `none` and the objective constant | `simplexPivot_none` | 267 |
| 3 loop, error; item 5 third theorem | `simplexPivot_error` | 299 |
| 4 optimal | `Dict.Feasible.feasiblePoint_extend_zero`, `Dict.FeasiblePoint.le_constant` | 324, 337 |
| 4 unbounded | `Dict.Feasible.feasiblePoint_extend_single`, `Dict.Feasible.exists_feasiblePoint_gt` | 353, 374 |
| 5 packaged | `simplexPivot_optimal`, `simplexPivot_unbounded`, with the statements of `plan.md:90-97` | 384, 395 |

The things the brief asks to watch:

- **The `row.constant ≥ 0` filter.** Item 1 carries `0 ≤ r.constant` as a
  hypothesis in the minimality and in the `none` case, which is what makes
  both true without `Feasible`. Under `Feasible` the hypothesis is
  `constant_nonneg`. Correct as written.
- **The objective row is skipped.** Gives `l ≠ z`, and the `v ≠ z` in both
  bullets. Correct as written.
- **Ties.** The plan's minimality is `≤` on the ratios, which a tie satisfies.
  It does not say which of the tied rows leaves, and soundness does not need
  it. The same call of `minimumBy_not_lt` gives the tie-break (`l ≤ v` when
  the ratios are equal) as its second conjunct (`Plan.lean:135-138` uses the
  first only); the termination branch can take it from there.
- **`coeff = 0` against an absent key.** Stating item 1 with `coeff` is right:
  the solver's `some coeff` with `coeff < 0` is `coeff row.varMapSum e < 0`,
  and both an absent key and a zero coefficient are excluded by it. `pivot`
  needs the lookup `row.varMapSum[e]? = some c`, and that comes back from the
  coefficient in one step, because a nonzero coefficient is a key
  (`getElem?_of_coeff_neg`, `:113`). I used it three times; see point 6.
- **The entering variable is not `z` and not basic.** Not stated in the plan,
  and not needed as a statement: it follows from `WellFormed` and `c ≠ 0`
  inside `step` (`:215-216`).

**Change.** None. One form I recommend for item 1: prove the membership lemma

```lean
theorem mem_ratios {z e : Var} {d : Dict} {p : SimplexNum × Var} :
    p ∈ simplexPivot.ratioTest.ratios z d e ↔
      ∃ row c, d[p.2]? = some row ∧ p.2 ≠ z ∧ row.varMapSum[e]? = some c ∧ c < 0 ∧
        0 ≤ row.constant ∧ p.1 = row.constant / (-c)
```

first (`Plan.lean:85`). Both bullets of item 1 are then a few lines each, and
it is the only place `ratios` is unfolded.

---

## Coverage

### 5. should: `Feasible` under any pivot

**Evidence.** `removeBasic` calls `pivot` outside `simplexPivot`
(`TwoPhase.lean:193`), on a row with constant 0 and a coefficient of either
sign. The phase-one branch has to show the result is still `Feasible`, and
item 2 does not apply: it takes `ratioTest z d e = some l`. The general fact
is what item 2 is proved from in `Plan.lean` (`step` applies it at `:218`), so
stating it costs nothing here:

```lean
/-- `Feasible` is kept by a pivot on a row other than the objective's whenever
the new constants are non-negative. -/
theorem pivot_feasible {z l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hf : d.Feasible z) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hlz : l ≠ z) (hstep : 0 ≤ row.constant / (-c))
    (hrest : ∀ (v : Var) (r : DictValue), d[v]? = some r → v ≠ z → v ≠ l →
      0 ≤ r.constant + coeff r.varMapSum e * (row.constant / (-c)))
    (h : pivot l e d = .ok d') : d'.Feasible z

/-- A pivot on a row with constant 0 keeps `Feasible`, whatever the sign of the
pivot coefficient. This is the pivot of `removeBasic`. -/
theorem pivot_feasible_of_constant_eq_zero {z l e : Var} {d d' : Dict} {row : DictValue}
    {c : SimplexNum} (hf : d.Feasible z) (hrow : d[l]? = some row)
    (hc : row.varMapSum[e]? = some c) (hlz : l ≠ z) (hzero : row.constant = 0)
    (h : pivot l e d = .ok d') : d'.Feasible z
```

(`Plan.lean:160`, `:178`.) Neither needs `c ≠ 0`. With the definition of
point 1, neither needs `l ≠ z` (`PlanB.lean:160`, `:177`); with the plan's
definition `l ≠ z` is what keeps `z` basic.

**Change.** Add both to item 2, before "One step", and say that the second
bullet of "One step" is the first of them with `hstep` and `hrest` from the
ratio test.

### 6. should: item 4 as separate lemmas; the arithmetic named

**Evidence.** Item 4 states each certificate as one claim under hypotheses
only part of it uses. The phase branches need the parts:

- The basic solution of a `Feasible` dictionary is a `FeasiblePoint`. This
  needs no certificate and, with point 1, no objective row. It is
  `Sound.feasible` (the dictionary phase one returns has a feasible point),
  and the plan's bundled form cannot be applied there, because nothing says
  the returned dictionary's objective row has no positive coefficient.
- The bound `y z ≤ rowz.constant` uses `WellFormed` only, not the constants.

Statements (`Plan.lean:318-380`; the first as `PlanB.lean:428`):

```lean
theorem Dict.feasiblePoint_congr (h : ∀ x, Dict.Sat d' x ↔ Dict.Sat d x) (x : Assignment) :
    d'.FeasiblePoint z x ↔ d.FeasiblePoint z x
theorem Dict.Feasible.feasiblePoint_extend_zero (hf : d.Feasible z) :
    d.FeasiblePoint z (d.extend (fun _ => 0))
theorem Dict.FeasiblePoint.le_constant (hwf : d.WellFormed) (hz : d[z]? = some rowz)
    (hopt : ∀ v, coeff rowz.varMapSum v ≤ 0) (hy : d.FeasiblePoint z y) : y z ≤ rowz.constant
theorem Dict.Feasible.feasiblePoint_extend_single (hf : d.Feasible z)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    (ht : 0 ≤ t) : d.FeasiblePoint z (d.extend (fun w => if w = e then t else 0))
theorem Dict.Feasible.exists_feasiblePoint_gt (hf : d.Feasible z) (hz : d[z]? = some rowz)
    (hpos : 0 < coeff rowz.varMapSum e) (hray : …) (bound : SimplexNum) :
    ∃ y, d.FeasiblePoint z y ∧ bound < y z
```

The values at `z` are the library's `Dict.extend_zero_of_getElem?_eq_some` and
`Dict.extend_single_of_getElem?_eq_some`; no new lemma. `feasiblePoint_congr`
is used twice in item 5 and will be used again across `removeBasic`'s pivots.

**The arithmetic.** The plan says a missing general lemma goes into the
library and names none. Core `Rat` has the strict `Rat.lt_div_iff` and
`Rat.div_lt_iff`, no `≤` form and no `div_nonneg`. The step and the ray need
(`Plan.lean:42-66`):

```lean
theorem le_div_iff_mul_le {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b
theorem div_nonneg_of_pos {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b
theorem add_mul_nonneg_of_le_div {b s t : SimplexNum} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hmin : s < 0 → t ≤ b / (-s)) : 0 ≤ b + s * t
theorem exists_nonneg_lt_add_mul (k c bound : SimplexNum) (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ bound < k + c * t
```

and, from a coefficient back to the lookup `pivot` takes:

```lean
theorem getElem?_eq_some_coeff_of_coeff_ne_zero {expr : VarLitMapSum} {v : Var}
    (h : coeff expr v ≠ 0) : expr[v]? = some (coeff expr v)
```

which is `getElem?_eq_some_coeff (mem_of_coeff_ne_zero h)`.

**Change.** Replace the two bullets of item 4 by the five statements above.
Add to "Rules": the first two arithmetic lemmas go in `MapLemmas.lean`, in a
section "Order and division on `Rat`" before `signum` (where
`div_nonneg_of_signum_eq` already is); the lookup lemma goes in
`LinearExpr.lean` after `getElem?_eq_some_coeff`; the other two arithmetic
lemmas are specific to the step and the ray and stay in the new files.

### 7. What the phase branches do not need from here

I traced each use of `simplexPivot` in the two phases against item 5.

- **Phase one** reads the constant of the result's objective row and answers
  on its sign (`TwoPhase.lean:339-358`). All three branches, and the `none`
  answer (`:359`), follow from `simplexPivot_optimal` and
  `simplexPivot_unbounded` together with one fact about the start dictionary
  that belongs to phase one: at every solution, `z` is minus the sum of the
  artificial variables. "Infeasible" uses the bound; "feasible" and "the
  positive case is impossible" use the basic solution and its value at `z`;
  "unbounded cannot happen" uses `bound := 0`.
- **Phase two** needs the same two theorems and the value of the phase-two
  objective row at a solution, which is phase two's.
- **The result's objective row in terms of solutions** is in item 5 already:
  `d'[z]? = some rowz'` with `∀ x, Sat d' x ↔ Sat d x`.
- **`z`'s row is never the leaving row**: in item 2 as `d'[z]? = some rowz'`.
- **The basis stays within the starting dictionary's variables**: soundness
  does not use it. `displayResults` reads constants, and the reported keys are
  cut down to the original variables by `postprocess`. Termination needs it,
  and has `mem_of_pivot_eq_ok`, `mem_pivotEnteringRow` and `mem_substitute`.
- **`Feasible` under `insert`, `erase` and the `withoutKeys` map**
  (`TwoPhase.lean:192`, `:204`, `:332`, `:441`): needed by the phase branches,
  not attempted here. With point 1 each has `Feasible` on both sides.

**Change.** None.

---

## Scope

### 8. minor: where item 4 goes, and one bullet without a consumer

**Item 4's file.** Not a file of its own. Item 4 uses `Proofs/Dict.lean`, the
sign lemma `DictValue.value_le_constant` and one arithmetic lemma; no `pivot`,
no `simplexPivot`, no `Fuel` (`Plan.lean:315-380`). It is what the two
definitions mean, so it belongs with them in `Feasible.lean`, as the `extend`
lemmas are with `Dict.extend`. `Feasible.lean` then imports `Proofs/Dict.lean`
only, and `SimplexPivot.lean` has items 1, 2, 3 and 5 and the two lemmas of
point 5.

**The objective constant.** "The objective constant does not decrease" is in
item 2 (one step) and in item 3 (the whole run). Nothing in items 4 and 5 uses
either: my proofs of item 5 discard that conjunct (`Plan.lean:390`, `:398`).
The phase branches do not use it (point 7). Termination will use the one-step
form. The whole-run form costs an extra quantified conjunct in both loop
theorems and six lines in each proof.

**Change.** In `plan.md:17` and `:40`, put item 4 under `Feasible.lean`.
Optional: drop the fourth bullet of item 3 and keep the fourth bullet of
item 2.
