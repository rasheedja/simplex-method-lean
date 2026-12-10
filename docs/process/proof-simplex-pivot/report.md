# Report: `proof/simplex-pivot` implementation

Everything in the plan (with Revision 2 and the two notes of plan review
round 2) is proved. No statement was weakened, none turned out false, and the
verification passes.

| | |
|---|---|
| New files | `Linear/Simplex/Proofs/Feasible.lean` (242 lines), `Linear/Simplex/Proofs/SimplexPivot.lean` (510 lines) |
| Edited | `Proofs/MapLemmas.lean` (2 lemmas in one new section, one bullet of the module doc), `Proofs/LinearExpr.lean` (1 lemma), `Linear.lean` (two import lines at the end) |
| Not edited | every other tracked file; no git writes |
| Declarations | `Feasible.lean`: 2 definitions, 8 theorems. `SimplexPivot.lean`: 17 theorems. Library: 3 theorems |
| Base | `a8aea84` |
| Added under `docs/process/proof-simplex-pivot/` | `impl-check/Axioms.lean`, `impl-check/Statements.lean`, `axioms.out`, this report |

Two things to know before reading on:

- **`ratioTest_eq_some` has the tie-break**, in the form
  `plan-review-round2.md` fixes. That file and `scratch/TieBreak.lean` appeared
  while I was reading the library; I followed them, including its two notes
  (no `l ≠ z` in the two `pivot_feasible` lemmas; the two "is a feasible
  point" lemmas take `hf` only and conclude the point only).
- **The reviewer's scratch files no longer compile against this tree**, as
  after the pivot branch: `Plan.lean`, `PlanB.lean` and `TieBreak.lean` each
  `import Linear` and then declare what the library now exports (23, 24 and 4
  "has already been declared" errors, and a few that follow from them). I did
  not edit them. `impl-check/Statements.lean` takes their place as the check
  that the agreed statements hold.

## Verification

Run from the worktree root, in this order, after the last edit to any file
under `Linear/`.

| Step | Result |
|---|---|
| `rm -rf .lake/build`, then `nix develop -c lake build` | exit 0, 34 jobs, no errors, no warnings |
| `nix develop -c lake build Test` | exit 0, 18 jobs, no errors, no warnings |
| whole-word grep for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/` and `Linear.lean` | no hits |
| bare `simp` in the two new files and in the lines added to the library | none; every call is `simp only [...]` |
| `#print axioms`, `docs/process/proof-simplex-pivot/axioms.out` | 30 named declarations (10 + 17 + 3), each `[propext, Classical.choice, Quot.sound]` |
| completeness check at the end of `axioms.out` | "Feasible and SimplexPivot: checked 46 theorems and 9 other declarations", "MapLemmas and LinearExpr: checked 249 theorems and 15 other declarations", "all depend on at most propext, Classical.choice, Quot.sound" |
| `impl-check/Statements.lean` | exit 0, no output |

The only `warning` line in either build log is nix's "Git tree is dirty".

`axioms.out` is produced by `impl-check/Axioms.lean`, modelled on the one of
`proof-pivot`. Its list is generated from the `theorem`/`def`/`structure`
lines of the two new files, and its last command walks every declaration Lean
recorded for the two new modules and the two edited library modules,
auxiliary ones included. To rerun:

    nix develop -c lake env lean docs/process/proof-simplex-pivot/impl-check/Axioms.lean \
      > docs/process/proof-simplex-pivot/axioms.out 2>/dev/null

`impl-check/Statements.lean` writes out each statement the plan and the two
reviews fix, as they write it (`Dict.Sat d' x`, explicit binders), and closes
it with the library's theorem. It has one `example` per deliverable: the two
definitions, the five arithmetic and lookup lemmas, `mem_ratios`, the two
ratio-test theorems, the two `pivot_feasible` lemmas, the step, the two loop
theorems, the five statements of item 4 and the three packaged theorems. To
rerun:

    nix develop -c lake env lean docs/process/proof-simplex-pivot/impl-check/Statements.lean

## Deviations

None weakens a statement. Each is a change of form, a rename, a
strengthening, or an addition.

1. **Renames** of helpers the plan does not name. The names the plan and the
   reviews fix are unchanged.

   | Scratch (`PlanB.lean`) | Here | Why |
   |---|---|---|
   | `step` | `simplexPivot_step` | `Linear.Simplex.step` says nothing from outside the file |
   | `entering_pos` | `coeff_pos_of_minKey?_filter_eq_some` | named for its hypothesis, next to `minKey?_filter_eq_some_coeff` |
   | `no_entering_nonpos` | `coeff_nonpos_of_minKey?_filter_eq_none` | the same, next to `coeff_eq_zero_of_minKey?_filter_eq_none` |
   | `getElem?_of_coeff_neg` | gone | it is the library's new `getElem?_eq_some_coeff_of_coeff_ne_zero` with `Rat.ne_of_lt` |
   | `Dict.Feasible.feasiblePoint_extend_zero'` | `Dict.Feasible.feasiblePoint_extend_zero` | round 2, note 2: the form without `hz` is the deliverable |

   `ratioLt_irrefl`, `ratioLt_trans`, `mem_ratios`, `simplexPivot_some`,
   `simplexPivot_none` and `exists_objectiveRow_of_simplexPivot_eq_ok` keep the
   reviewer's names.

2. **`ratioTest_eq_none` takes `v` and `r` implicitly.** The scratch form has
   `(v : Var) (r : DictValue)` explicit; `hv : d[v]? = some r` determines
   both. The statement is otherwise the same, and `Statements.lean` recovers
   the fully quantified form of the plan from it.

3. **The two entering-variable lemmas are stated for any expression**, not
   for `rowz.varMapSum`. They are the two `minKey?` lemmas of
   `LinearExpr.lean` for the test `c > 0`. They stay in `SimplexPivot.lean`
   because the test is the solver's.

4. **`exists_objectiveRow_of_simplexPivot_eq_ok` holds for every amount of
   fuel**, not only `fuel + 1`: with no fuel the run does not answer. A
   strengthening; the three inductions use it at `fuel + 1`.

5. **`simplexPivot_some` says that the objective row exists.** The plan's
   first bullet of item 3 reads "for `d'[z]? = some rowz'`: …"; the theorem
   concludes `∃ rowz', d'[z]? = some rowz' ∧ ∀ v, coeff rowz'.varMapSum v ≤ 0`,
   as `PlanB.lean` does. `Statements.lean` derives the plan's form.

6. **Item 3 has no whole-run objective constant** (Revision 2 item 7), so the
   two loop theorems lose the last conjunct that `PlanB.lean` still carries.
   `simplexPivot_step` keeps its fourth bullet.

7. **Dot notation in the statements.** Where a variable has the type `Dict`
   the library writes `d'.Sat x`, `d.FeasiblePoint z y`,
   `d'.extend (fun _ => 0)`, as `Proofs/Pivot.lean` does. These are the terms
   the plan writes as `Dict.Sat d' x` and so on; `Statements.lean` checks each
   in the plan's spelling.

8. **`simplexPivot_error` finds the objective row with
   `TreeMap.getElem?_eq_some_getElem`**, so inside its proof the row is
   `d[z]`. The statement is the agreed one.

9. **Proofs made explicit** where the scratch file used bare `simp` or `grind`
   on something other than arithmetic:

   | Lemma | Scratch | Here |
   |---|---|---|
   | `ratioLt_irrefl` | `simp [Rat.lt_irrefl]` | `rw` with `decide_eq_false`, `Bool.and_false`, `Bool.or_false` |
   | `ratioLt_trans` | `simp only […]`, then `grind` | `simp only […]`, then the four cases with `Std.lt_trans`, `Nat.lt_trans` and `▸` |
   | `mem_ratios`, forwards | `by_cases`, two bare `simp` and two `simp only` | `dsimp only`, then `split` on the `if`, the `match` and the inner `if` of the solver |
   | `mem_ratios`, backwards | `simp only` with five lemmas, then `rw` | `dsimp only`, `ite_eq_left`, `simp only [hc]`, `ite_eq_left` |
   | `coeff_nonpos_of_minKey?_filter_eq_none` | `grind` | `Rat.not_lt`, the library lemma, `Rat.lt_irrefl` |

   `grind` is left in ten places, each a goal of `Rat` arithmetic from
   hypotheses in the context, as the library's conventions allow.

10. **Additions**, each the form a caller will want:

    | Lemma | Use |
    |---|---|
    | `Dict.FeasiblePoint.sat`, `Dict.FeasiblePoint.nonneg` | the two parts of a feasible point by name; `FeasiblePoint` is a `def`, so without them a proof writes `.1` and `.2` |

## Lemmas added to the library

As Revision 2 item 6 places them.

`Proofs/MapLemmas.lean`, in a new section "Order and division on `Rat`"
before `signum`, with one bullet added to the contents list of the module
doc:

```lean
theorem le_div_iff_mul_le {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b
theorem div_nonneg_of_pos {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b
```

`Proofs/LinearExpr.lean`, after `getElem?_eq_some_coeff`:

```lean
theorem getElem?_eq_some_coeff_of_coeff_ne_zero {expr : VarLitMapSum} {v : Var}
    (h : coeff expr v ≠ 0) : expr[v]? = some (coeff expr v)
```

In the new files, as agreed: `exists_nonneg_lt_add_mul` in `Feasible.lean`
(the ray), `add_mul_nonneg_of_le_div` in `SimplexPivot.lean` (the step).

Nothing else was missing. Core has no `Rat.lt_trans`; `ratioLt_trans` uses
`Std.lt_trans`, which applies to `Rat`.

## Final statements: `Proofs/Feasible.lean`

Imports `Proofs/Dict.lean` only. No `pivot`, no `simplexPivot`.

### Definitions

Exactly those of the plan with Revision 2 items 1 and 2. The doc comment of
`FeasiblePoint` carries the sentence item 2 asks for.

```lean
structure Dict.Feasible (z : Var) (dict : Dict) : Prop where
  wellFormed : dict.WellFormed
  constant_nonneg : ∀ (var : Var) (row : DictValue), dict[var]? = some row → var ≠ z →
    0 ≤ row.constant

def Dict.FeasiblePoint (z : Var) (dict : Dict) (x : Assignment) : Prop :=
  Dict.Sat dict x ∧ ∀ var, var ≠ z → 0 ≤ x var
```

### Feasible points

```lean
theorem Dict.FeasiblePoint.sat (h : d.FeasiblePoint z x) : d.Sat x
theorem Dict.FeasiblePoint.nonneg (h : d.FeasiblePoint z x) {v : Var} (hvz : v ≠ z) : 0 ≤ x v
theorem Dict.feasiblePoint_congr (h : ∀ x, d'.Sat x ↔ d.Sat x) (x : Assignment) :
    d'.FeasiblePoint z x ↔ d.FeasiblePoint z x
```

### The basic solution (the optimality certificate)

```lean
theorem Dict.Feasible.feasiblePoint_extend_zero (hf : d.Feasible z) :
    d.FeasiblePoint z (d.extend (fun _ => 0))
theorem Dict.FeasiblePoint.le_constant {rowz : DictValue} (hwf : d.WellFormed)
    (hz : d[z]? = some rowz) (hopt : ∀ v, coeff rowz.varMapSum v ≤ 0) {y : Assignment}
    (hy : d.FeasiblePoint z y) : y z ≤ rowz.constant
```

### The ray of one variable (the unboundedness certificate)

```lean
theorem exists_nonneg_lt_add_mul (k c bound : SimplexNum) (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ bound < k + c * t
theorem Dict.Feasible.feasiblePoint_extend_single (hf : d.Feasible z)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    {t : SimplexNum} (ht : 0 ≤ t) :
    d.FeasiblePoint z (d.extend (fun w => if w = e then t else 0))
theorem Dict.Feasible.exists_feasiblePoint_gt {rowz : DictValue} (hf : d.Feasible z)
    (hz : d[z]? = some rowz) (hpos : 0 < coeff rowz.varMapSum e)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    (bound : SimplexNum) : ∃ y, d.FeasiblePoint z y ∧ bound < y z
```

The values of the two points at `z` are the library's
`Dict.extend_zero_of_getElem?_eq_some` and
`Dict.extend_single_of_getElem?_eq_some`.

## Final statements: `Proofs/SimplexPivot.lean`

Imports `Solver/TwoPhase.lean`, `Proofs/Fuel.lean`, `Proofs/Pivot.lean`,
`Proofs/Feasible.lean`. In every statement `z`, `e`, `l`, `v` are `Var`, `d`,
`d'` are `Dict`, `fuel` is `Nat`, and all are implicit unless shown.

### Item 1: the ratio test

```lean
theorem ratioLt_irrefl (a : SimplexNum × Var) :
    (decide (a.1 < a.1) || (a.1 == a.1 && decide (a.2 < a.2))) = false
theorem ratioLt_trans (a b c : SimplexNum × Var)
    (hab : (decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))) = true)
    (hbc : (decide (b.1 < c.1) || (b.1 == c.1 && decide (b.2 < c.2))) = true) :
    (decide (a.1 < c.1) || (a.1 == c.1 && decide (a.2 < c.2))) = true

theorem mem_ratios {z e : Var} {d : Dict} {p : SimplexNum × Var} :
    p ∈ simplexPivot.ratioTest.ratios z d e ↔
      ∃ row c, d[p.2]? = some row ∧ p.2 ≠ z ∧ row.varMapSum[e]? = some c ∧ c < 0 ∧
        0 ≤ row.constant ∧ p.1 = row.constant / (-c)

theorem ratioTest_eq_some {z e l : Var} {d : Dict}
    (h : simplexPivot.ratioTest z d e = some l) :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v)

theorem ratioTest_eq_none {z e : Var} {d : Dict} (h : simplexPivot.ratioTest z d e = none)
    {v : Var} {r : DictValue} (hvz : v ≠ z) (hv : d[v]? = some r) (hconst : 0 ≤ r.constant) :
    0 ≤ coeff r.varMapSum e
```

`mem_ratios` is the only place where `simplexPivot.ratioTest.ratios` is
unfolded. `simplexPivot.ratioTest` is unfolded in the two theorems after it
and nowhere else. `simplexPivot` itself is never unfolded: the loop uses
`simplexPivot_zero` and the four conditional equations of `Proofs/Fuel.lean`.

### The entering variable

```lean
theorem coeff_pos_of_minKey?_filter_eq_some {expr : VarLitMapSum} {e : Var}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = some e) : 0 < coeff expr e
theorem coeff_nonpos_of_minKey?_filter_eq_none {expr : VarLitMapSum}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = none) (v : Var) : coeff expr v ≤ 0
```

### Item 2: `Feasible` under a pivot, and one step

```lean
theorem pivot_feasible (hf : d.Feasible z) (hrow : d[l]? = some row)
    (hc : row.varMapSum[e]? = some c) (hstep : 0 ≤ row.constant / (-c))
    (hrest : ∀ (v : Var) (r : DictValue), d[v]? = some r → v ≠ z → v ≠ l →
      0 ≤ r.constant + coeff r.varMapSum e * (row.constant / (-c)))
    (h : pivot l e d = .ok d') : d'.Feasible z

theorem pivot_feasible_of_constant_eq_zero (hf : d.Feasible z) (hrow : d[l]? = some row)
    (hc : row.varMapSum[e]? = some c) (hzero : row.constant = 0)
    (h : pivot l e d = .ok d') : d'.Feasible z

theorem add_mul_nonneg_of_le_div {b s t : SimplexNum} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hmin : s < 0 → t ≤ b / (-s)) : 0 ≤ b + s * t

theorem simplexPivot_step {z l e : Var} {d : Dict} {rowz : DictValue} (hf : d.Feasible z)
    (hz : d[z]? = some rowz)
    (he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e)
    (hl : simplexPivot.ratioTest z d e = some l) :
    ∃ d', pivot l e d = .ok d' ∧ d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      ∃ rowz', d'[z]? = some rowz' ∧ rowz.constant ≤ rowz'.constant
```

Neither `pivot_feasible` lemma takes `c ≠ 0` or `l ≠ z`. The feasibility
bullet of `simplexPivot_step` is `pivot_feasible` with `hstep` from
`div_nonneg_of_pos` and `hrest` from the minimality of the ratio test through
`add_mul_nonneg_of_le_div`. That the entering variable is not basic, and so is
not `z`, comes from `WellFormed` and the nonzero pivot coefficient inside the
proof; it is not a hypothesis.

### Item 3: the loop

```lean
theorem exists_objectiveRow_of_simplexPivot_eq_ok {r : Option Dict}
    (h : simplexPivot fuel z d = .ok r) : ∃ rowz, d[z]? = some rowz

theorem simplexPivot_some {d' : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok (some d')) :
    d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      ∃ rowz', d'[z]? = some rowz' ∧ ∀ v, coeff rowz'.varMapSum v ≤ 0

theorem simplexPivot_none (hf : d.Feasible z) (h : simplexPivot fuel z d = .ok none) :
    ∃ (d' : Dict) (rowz' : DictValue) (e : Var), d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      d'[z]? = some rowz' ∧ 0 < coeff rowz'.varMapSum e ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d'[v]? = some r → 0 ≤ coeff r.varMapSum e

theorem simplexPivot_error {err : SolverError} (hf : d.Feasible z) (hz : z ∈ d)
    (h : simplexPivot fuel z d = .error err) : err = .outOfFuel
```

### Item 5: the packaged results

```lean
theorem simplexPivot_optimal {d' : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok (some d')) :
    ∃ rowz', d'[z]? = some rowz' ∧ d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      d.FeasiblePoint z (d'.extend (fun _ => 0)) ∧
      d'.extend (fun _ => 0) z = rowz'.constant ∧
      ∀ y, d.FeasiblePoint z y → y z ≤ rowz'.constant

theorem simplexPivot_unbounded (hf : d.Feasible z) (h : simplexPivot fuel z d = .ok none) :
    ∀ bound, ∃ y, d.FeasiblePoint z y ∧ bound < y z
```

The third packaged theorem is `simplexPivot_error` above: it is proved by the
induction on the fuel, so it sits with the loop.

## What was hard

Little: `PlanB.lean` and `TieBreak.lean` had every statement proved, and the
work was turning them into the library's style.

- **`mem_ratios` without bare `simp`.** The candidate list is a `filterMap`
  over a pattern-matching `fun (basicVar, row) => …` with an `if`, a `match`
  and a second `if` inside. After `rintro ⟨⟨v, row⟩, …⟩` the hypothesis still
  holds the matcher applied to the pair; `dsimp only` reduces it, and then
  three `split`s follow the solver's three tests in order, each with one
  `rename_i`. Backwards, the lookup under the `match` is rewritten with
  `simp only [hc]`; the two `if`s are `ite_eq_left`.
- **The order of the ratio test.** `a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)` is
  a `Bool` built from `decide`s. Transitivity is four cases after one
  `simp only`; core has no `Rat.lt_trans`, and `Std.lt_trans` does the one
  step that needs it.
- **An existential over three types.** In `simplexPivot_none`,
  `∃ d' rowz' e, d'.Feasible z ∧ …` does not elaborate: dot notation needs the
  type of `d'` before unification finds it. The binders are annotated,
  `∃ (d' : Dict) (rowz' : DictValue) (e : Var), …`. With `Dict.Feasible z d'`
  the unannotated form works, which is how `Statements.lean` writes it.
- **The module doc quotes three theorem statements**, so a list of
  declarations made from the `theorem` lines of the whole file has three
  duplicates. `impl-check/Axioms.lean` was generated from the text after
  `namespace Linear.Simplex`.

## For the next branches

Not done here, and not asked for; noted because the proofs made them visible.

- `simplexPivot_error` needs `z ∈ d` and the two answer theorems do not. A
  phase proof that wants "the run does not report impossible" has to show the
  objective row is in the start dictionary; a proof about an answer gets it
  from `exists_objectiveRow_of_simplexPivot_eq_ok`.
- `pivot_feasible` asks for `hstep` even when the entering variable is `z`,
  where the new row needs no sign. Under `WellFormed` the entering variable of
  a pivot with `c ≠ 0` is never basic, so no caller meets that case.
- `Feasible` under `insert`, `erase` and the `withoutKeys` map
  (`plan-review-round1.md`, point 7) is still to do, in the phase branches.
