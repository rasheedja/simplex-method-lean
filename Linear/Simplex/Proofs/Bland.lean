import Linear.Simplex.Proofs.SimplexPivot

/-!
# Bland's rule: the pivoting loop visits no basis twice

`simplexPivot` chooses its pivots by Bland's rule. The entering variable is
the least variable with a positive coefficient in the objective row. The
leaving variable is taken among the rows that limit the entering variable the
most, and is the least basic variable among those. `Proofs/SimplexPivot.lean`
proves that the answers of the loop are true and never uses that the least
variable was chosen, in either selection. This file proves what the choice is
for: started on a feasible dictionary, the loop never comes back to a set of
basic variables it has already been at. `Proofs/SimplexPivotTermination.lean`
counts the possible sets and concludes that the loop stops.

Nothing here mentions fuel, constraints or phases.

## What is proved

```
theorem Dict.coeff_eq_evalLinear_direction {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (e : Var) :
    coeff r₁.varMapSum e = evalLinear r₂.varMapSum (d₁.direction e)

theorem IsRun.basis_ne_of_lt (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {i j : Nat}
    (hij : i < j) (hj : j ≤ n) : ¬ ∀ v, v ∈ D i ↔ v ∈ D j
```

The first is Bland's identity between the rows of one variable in two
dictionaries. The second says that no basis occurs twice in a run:
`IsRun z n D E L` says that the loop, with objective variable `z`, makes `n`
pivots in a row through the dictionaries `D 0, …, D n`, and `v ∈ D k` says
that `v` is basic in `D k`.

Both are steps of the termination proof, not end results. The end result is
`simplexPivot_terminates` of `Proofs/SimplexPivotTermination.lean`, and its
statement uses no definition of this file.

## The definitions, for the proofs only

* `Dict.direction d e` is the direction of the ray of `e` in `d`: the
  assignment that says how fast each variable moves when the non-basic
  variable `e` grows and the other non-basic variables stay 0. It is a
  definition for the proofs of this file. No main theorem mentions it, and a
  later file should not either.
* `PivotStep z d e l d'` says that the loop of `simplexPivot`, with objective
  variable `z`, pivots on the dictionary `d`: it selects `e` to enter and `l`
  to leave, and goes on with `d'`. `IsRun z n D E L` says that `n` such
  iterations follow one another: at `D k` the variable `E k` enters, `L k`
  leaves, and the loop goes on with `D (k + 1)`. The two are definitions for
  the proofs of this file and of `Proofs/SimplexPivotTermination.lean` only.
  No main theorem mentions them, and a later file should not either.

`PivotStep` is a statement about the solver's own functions (the selection
`minKey?` of a `filter`, `simplexPivot.ratioTest`, `pivot`), with the
hypotheses of the conditional equation `simplexPivot_succ_of_pivot` of
`Proofs/Fuel.lean`. `Proofs/SimplexPivotTermination.lean` derives it from the
solver's equations.

A run is three sequences indexed by position, because the argument is about
positions: "the largest variable that enters", "the position where it leaves",
"from there to the end".

## The argument

A row reads `x_b = constant + Σ coeff · x_j`, and the row of the objective
variable `z` is the objective, which the loop maximises. The basic solution
of a dictionary puts 0 at every non-basic variable, so every basic variable
has the constant of its row, and the objective value is the constant of the
row of `z`.

Suppose a run `D 0, …, D n` with `n > 0`, from a feasible dictionary, ends on
the basis it started with (`IsRun.basis_ne` derives a contradiction).

1. **Nothing moves.** A pivot keeps the solutions. So `D 0` and `D n` have
   the same basis and the same solutions, and therefore the same basic
   solution. The objective value of the basic solution does not decrease
   along a run, so it is the same at every position. An iteration raises it
   by the length of the step times the coefficient of the entering variable,
   which is positive. So every step has length 0, the basic solution does not
   move, and every `D k` has the same one.
2. **The largest entering variable.** Let `t = E q` be the largest variable
   that enters during the run. It also leaves, at some position `p`:
   otherwise it would stay basic from `q + 1` to `n`, so it would be basic at
   0, so it would stay basic up to `q`, where it enters, and a basic variable
   does not enter. Let `s = E p` be the variable that enters when `t` leaves.
   Then `s ≤ t`, and `s ≠ t` because the entering variable of an iteration is
   not basic and the leaving one is. So `s < t`.
3. **Bland's identity between `D p` and `D q`.** Write `c` for the
   coefficients of the objective row of `D p`, `c*` for those of the
   objective row of `D q`, and `a_i` for the coefficient of `s` in the row of
   `i` in `D p`. Then `c_s = c*_s + Σ c*_i · a_i`, where `i` runs over the
   basic variables of `D p`. To see it, raise `s` from 0 to 1 in `D p` and
   keep the other non-basic variables at 0: a basic `i` moves by `a_i`, and
   `z` by `c_s`. Both points solve `D p`, so they solve `D q`, and its
   objective row says that `z` moves by the right-hand side. Since `s` enters
   at `D p`, `c_s > 0`. Since `t` is the least variable with a positive
   coefficient at `D q` and `s < t`, `c*_s ≤ 0`. So a term of the sum is
   positive: there is an `r`, basic in `D p`, with `c*_r · a_r > 0`. (In Lean
   the right-hand side is one sum over all variables, the value of the row at
   `Dict.direction`, so the proof also rules out an `r` that is not basic.)
4. **`r` is below `t`, and its row limits `s`.** `c*_r ≠ 0`, and in a
   feasible dictionary a basic variable has coefficient 0 in every row, so
   `r` is not basic in `D q`. In particular `r` is not `z`. It is basic in
   `D p`, so it enters somewhere: otherwise it would stay non-basic from `q`
   to `n`, so at 0, so up to `p`. Hence `r ≤ t`. And `r ≠ t`: the product at
   `t` is negative, because `c*_t > 0` (`t` enters at `D q`) and `a_t < 0`
   (the row of `t` limits `s` at `D p`, where `t` leaves). So `r < t`, so
   `c*_r ≤ 0` for the reason given for `s`, so `c*_r < 0` and `a_r < 0`: the
   row of `r` limits `s` in `D p`, as the row of `t` does.
5. **The ratio test would have taken `r`.** `r` is 0 in the basic solution of
   `D q`, where it is not basic, and `t` is 0 in the basic solution of
   `D (p + 1)`, where it is not basic. By 1 both are the basic solution of
   `D p`. So in `D p` the rows of `r` and of `t` have constant 0, their
   ratios tie at 0, and among tied rows the least variable leaves. The one
   that left is `t`, so `t ≤ r`. This contradicts `r < t`.

A run that is at one basis at two positions `i < j` contains a run from `D i`
that ends on its first basis, and `D i` is feasible (`IsRun.shift`,
`IsRun.basis_ne_of_lt`).

Compared with the textbook proof: the "fickle" variables are replaced by the
largest entering variable, which needs only "a basic variable stays basic
until it leaves" and "a non-basic variable stays non-basic until it enters";
the cycle is a run that starts at position 0, so nothing wraps around; and
the identity compares two points and not two rows at every point.

### Three points about this solver

* **The objective row is an ordinary row.** `z` does not enter (its
  coefficient is 0 in every row of a well-formed dictionary) and does not
  leave (the ratio test skips its row). The argument needs `r ≠ z` once, to
  apply the tie-break of the ratio test to the row of `r`, and never compares
  `z` with another variable. So it does not matter where `z` sits in the
  order of the variables.
* **The filter `constant ≥ 0` of the ratio test.** `PivotStep.leaving` gives
  the tie-break only against rows with a non-negative constant. The proof
  applies it to a row whose constant is 0.
* **Absent keys and zero coefficients.** Both selections are read as signs of
  `coeff`, and so is everything else here. A key with coefficient 0 and an
  absent key are not told apart.

## How the proofs are organised

Throughout, `e` is the entering variable and `l` the leaving variable of one
iteration; in a run they are `E k` and `L k`. In items 1 and 2, `t` is a
number, the parameter of a ray or the length of a step, as in
`Proofs/Dict.lean`; it is not the variable `t` of the argument above.

1. **The direction of a ray, and Bland's identity.** The points of the ray of
   `e` in `d` are the basic solution plus `t` times `d.direction e`
   (`Dict.extend_single_eq_add_mul`). Let `z` be basic in `d₁` and in `d₂`,
   with rows `r₁` and `r₂`, and let every solution of `d₁` solve `d₂`. The
   identity says that the coefficient of `e` in `r₁` is the value of the
   expression of `r₂` at the direction of the ray of `e` in `d₁`. In the usual
   notation, with `B` the basis of `d₁` and `a_ie` the coefficient of `e` in
   the row of `i` in `d₁`: `c_e = c*_e + Σ_{i ∈ B} c*_i a_ie` for `e` not
   basic in `d₁`, which is the case the argument uses (for a basic `e` the
   theorem holds without the term `c*_e`). The proof evaluates the equation of
   `z` in `d₂` at two solutions of `d₁`, the basic solution and the point of
   the ray at `t = 1`, and subtracts. Neither point need be non-negative,
   which is why `Dict.Sat` has no sign condition. The argument uses the
   identity as a sign fact (`Dict.exists_mul_direction_pos`).
2. **One pivoting iteration.** Bland's rule, as two statements about signs of
   `coeff` (`PivotStep.entering`, `PivotStep.leaving`); the basis after the
   iteration (`PivotStep.mem_iff`, and four lemmas that say on which side of
   it `e` and `l` are basic); feasibility and the solutions are kept
   (`PivotStep.feasible`, `PivotStep.sat_iff`); and the
   constants (`PivotStep.constants`): the new row of `e` has constant `t ≥ 0`,
   the length of the step, and the objective constant grows by `c_e · t` with
   `c_e > 0`. So the objective value of the basic solution does not decrease
   (`PivotStep.objective_le`), and if it did not change then `t = 0` and the
   basic solution is the same point (`PivotStep.extend_zero_eq`). After this
   section no proof of this file mentions `simplexPivot.ratioTest`, `minKey?`
   or `pivot`.
3. **Runs.** What holds at every position by induction along the run:
   feasibility, the solutions, the objective value
   (`IsRun.feasible`, `IsRun.sat_iff`, `IsRun.objective_le`); the two "stays
   until" lemmas (`IsRun.mem_of_mem`, `IsRun.not_mem_of_not_mem`); a part of a
   run is a run (`IsRun.shift`); and a finite sequence of numbers has a
   largest value (`exists_max_lt`).
4. **No basis occurs twice.** `IsRun.basis_ne` is the argument above, with
   its five steps as comments, and `IsRun.basis_ne_of_lt` moves it to any two
   positions.

## What is not here

* Termination itself: the counting of bases and the fuel are in
  `Proofs/SimplexPivotTermination.lean`.
* Any bound on the number of pivots, and any other fact about a run (that the
  selection depends on the dictionary only through coefficients, that a run
  is determined by its first dictionary).
* Any other pivoting rule. The proof is specific to Bland's: it uses "the
  least improving variable enters" at `D q` and "the least variable among the
  tied rows leaves" at `D p`. If the solver's rule changes, `IsRun.basis_ne`
  has to be proved again.
* The pivots of `removeBasic`, which the loop does not select.

## Conventions

* No lemma here is `@[simp]`: each is used by name.
* As in `Proofs/SimplexPivot.lean`: an argument that a hypothesis determines
  is implicit, and `Rat` arithmetic is closed by `grind` or a named `Rat.*`
  lemma. The signs of products, which `grind` does not decide, come from
  `Rat.mul_nonneg` and the section `RatMulSign` of `Proofs/MapLemmas.lean`.
* Nothing of the solver is unfolded: not `simplexPivot`, not
  `simplexPivot.ratioTest`, not `pivot`, and not `Dict.extend`. The proofs use
  the lemmas of `Proofs/SimplexPivot.lean`, `Proofs/Pivot.lean` and
  `Proofs/Dict.lean`.
* The basic solution of `d` is written `d.extend (fun _ => 0)` and the point
  of the ray of `e` at `t` is `d.extend (fun w => if w = e then t else 0)`, as
  in `Proofs/Dict.lean`.
* `omega` is used for positions in a run, which are written with `Nat`. It
  does not use a hypothesis whose type is written with `Var`, such as
  `E p ≤ E q`, so comparisons of variables are closed by named lemmas
  (`Nat.lt_of_le_of_ne`, `Nat.not_le_of_lt`).
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The direction of a ray, and Bland's identity

The ray of a variable `e` in a dictionary `d` is the set of points
`d.extend (fun w => if w = e then t else 0)`. It is a line: the basic solution
plus `t` times a direction that does not depend on `t`. -/

section Direction

/-- The direction of the ray of `e` in `d`: how fast each variable moves when
the non-basic variable `e` grows and the other non-basic variables stay 0. A
basic variable moves by its row's coefficient of `e`; `e` itself moves by 1; no
other variable moves. For the proofs of this file only. -/
def Dict.direction (dict : Dict) (e : Var) : Assignment :=
  fun var => match dict[var]? with
    | some row => coeff row.varMapSum e
    | none => if var = e then 1 else 0

/-- The direction at a basic variable: its row's coefficient of `e`. -/
theorem Dict.direction_of_getElem?_eq_some (d : Dict) (e : Var) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.direction e v = coeff row.varMapSum e := by
  simp only [Dict.direction, h]

/-- The direction at a variable that is not basic: 1 at `e`, 0 elsewhere. -/
theorem Dict.direction_of_not_mem (d : Dict) (e : Var) {v : Var} (hv : v ∉ d) :
    d.direction e v = if v = e then 1 else 0 := by
  simp only [Dict.direction, TreeMap.getElem?_eq_none hv]

/-- The points of the ray of `e`: the basic solution plus `t` times the
direction. -/
theorem Dict.extend_single_eq_add_mul (d : Dict) (e : Var) (t : SimplexNum) :
    d.extend (fun w => if w = e then t else 0)
      = fun v => d.extend (fun _ => 0) v + t * d.direction e v := by
  funext v
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv, d.extend_of_getElem?_eq_none _ hv,
      d.direction_of_not_mem e (not_mem_of_getElem?_eq_none hv)]
    by_cases hve : v = e
    · simp only [hve, ↓reduceIte]
      grind
    · simp only [hve, ↓reduceIte]
      grind
  | some row =>
    rw [d.extend_single_of_getElem?_eq_some e t hv, d.extend_zero_of_getElem?_eq_some hv,
      d.direction_of_getElem?_eq_some e hv]
    grind

/-- **Bland's identity.** Let `z` be basic in two dictionaries, with rows `r₁`
in `d₁` and `r₂` in `d₂`, and let every solution of `d₁` solve `d₂`. Then the
coefficient of `e` in `r₁` is the value of the expression of `r₂` at the
direction of the ray of `e` in `d₁`. In the usual notation, with `B` the basis
of `d₁`: `c_e = c*_e + Σ_{i ∈ B} c*_i a_ie` (the first term only when `e` is
not basic in `d₁`).

The two points compared, the basic solution of `d₁` and the point of the ray at
`t = 1`, are solutions of `d₁` and need not be non-negative. -/
theorem Dict.coeff_eq_evalLinear_direction {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (e : Var) :
    coeff r₁.varMapSum e = evalLinear r₂.varMapSum (d₁.direction e) := by
  have h0 := hsat _ (Dict.sat_extend h₁ (fun _ => 0)) z r₂ hr₂
  have h1 := hsat _ (Dict.sat_extend h₁ (fun w => if w = e then 1 else 0)) z r₂ hr₂
  rw [d₁.extend_single_eq_add_mul e 1, DictValue.value_add_mul, ← h0] at h1
  dsimp only at h1
  rw [d₁.extend_zero_of_getElem?_eq_some hr₁, d₁.direction_of_getElem?_eq_some e hr₁] at h1
  grind

/-- **Bland's identity, as the sign fact the termination proof uses.** If the
coefficient of `e` in the row of `z` in `d₁` is positive, then some variable
`v` has a coefficient in the row of `z` in `d₂` whose product with the
direction of the ray of `e` in `d₁` at `v` is positive. -/
theorem Dict.exists_mul_direction_pos {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z e : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (hpos : 0 < coeff r₁.varMapSum e) :
    ∃ v, 0 < coeff r₂.varMapSum v * d₁.direction e v := by
  rw [Dict.coeff_eq_evalLinear_direction h₁ hsat hr₁ hr₂ e] at hpos
  exact exists_mul_pos_of_evalLinear_pos _ _ hpos

end Direction

/-! ## One pivoting iteration of the loop

`PivotStep z d e l d'` says that the loop of `simplexPivot`, on the dictionary
`d`, pivots: it selects `e` to enter and `l` to leave, and goes on with `d'`.
The lemmas of this section are everything the termination proof reads off one
iteration; after them no proof of this file mentions
`simplexPivot.ratioTest`, `minKey?` or `pivot`. -/

section PivotStep

/-- **The entering variable is the least improving one.** A variable with a
positive coefficient in the objective row is not below the selected one. This
is `le_of_minKey?_filter_eq_some` for the test of `simplexPivot`, read as a
sign of `coeff`; `Proofs/SimplexPivot.lean` has the two companions that do not
depend on Bland's rule. -/
theorem le_of_coeff_pos_of_minKey?_filter_eq_some {expr : VarLitMapSum} {e : Var}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = some e) {v : Var} (hv : 0 < coeff expr v) :
    e ≤ v :=
  le_of_minKey?_filter_eq_some expr _ e h v _
    (getElem?_eq_some_coeff_of_coeff_ne_zero (Rat.ne_of_gt hv)) (decide_eq_true hv)

/-- One iteration of the loop of `simplexPivot` that pivots: on the dictionary
`d` the solver selects `e` to enter and `l` to leave, the pivot succeeds, and
the loop goes on with `d'`. For the proofs of `Proofs/Bland.lean` and
`Proofs/SimplexPivotTermination.lean` only. -/
def PivotStep (z : Var) (d : Dict) (e l : Var) (d' : Dict) : Prop :=
  ∃ rowz, d[z]? = some rowz ∧ (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e ∧
    simplexPivot.ratioTest z d e = some l ∧ pivot l e d = .ok d'

variable {z e l : Var} {d d' : Dict}

/-- **The entering variable (Bland's rule, first half).** It has a positive
coefficient in the objective row, and no variable below it has one. -/
theorem PivotStep.entering (h : PivotStep z d e l d') :
    ∃ rowz, d[z]? = some rowz ∧ 0 < coeff rowz.varMapSum e ∧
      ∀ v, 0 < coeff rowz.varMapSum v → e ≤ v := by
  obtain ⟨rowz, hz, he, -, -⟩ := h
  exact ⟨rowz, hz, coeff_pos_of_minKey?_filter_eq_some he,
    fun v hv => le_of_coeff_pos_of_minKey?_filter_eq_some he hv⟩

/-- **The leaving variable (Bland's rule, second half).** This is
`ratioTest_eq_some`: the row of `l` limits `e`, its ratio is the least, and
among the rows of least ratio `l` is the least variable. -/
theorem PivotStep.leaving (h : PivotStep z d e l d') :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v) := by
  obtain ⟨-, -, -, hl, -⟩ := h
  exact ratioTest_eq_some hl

/-- The basis after the iteration: the entering variable comes in and the
leaving variable goes out. -/
theorem PivotStep.mem_iff (h : PivotStep z d e l d') (v : Var) :
    v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l) := by
  obtain ⟨-, -, -, -, hpiv⟩ := h
  exact mem_of_pivot_eq_ok hpiv v

/-- The leaving variable is basic. -/
theorem PivotStep.leaving_mem (h : PivotStep z d e l d') : l ∈ d := by
  obtain ⟨-, row, hrow, -⟩ := h.leaving
  exact mem_of_getElem?_eq_some hrow

/-- The entering variable is not basic, in a well-formed dictionary: it has a
nonzero coefficient in the objective row. -/
theorem PivotStep.entering_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : e ∉ d := by
  obtain ⟨rowz, hz, hpos, -⟩ := h.entering
  exact hwf.not_mem_of_coeff_ne_zero hz (Rat.ne_of_gt hpos)

/-- The entering variable is basic after the iteration. -/
theorem PivotStep.entering_mem (h : PivotStep z d e l d') : e ∈ d' :=
  (h.mem_iff e).mpr (Or.inl rfl)

/-- The leaving variable is not basic after the iteration, in a well-formed
dictionary. -/
theorem PivotStep.leaving_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : l ∉ d' := by
  intro hl
  rcases (h.mem_iff l).mp hl with hle | ⟨-, hne⟩
  · exact h.entering_not_mem hwf (hle ▸ h.leaving_mem)
  · exact hne rfl

/-- The iteration keeps the dictionary feasible. -/
theorem PivotStep.feasible (hf : d.Feasible z) (h : PivotStep z d e l d') : d'.Feasible z := by
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨d'', hpiv', hf', -⟩ := simplexPivot_step hf hz he hl
  rw [hpiv] at hpiv'
  cases hpiv'
  exact hf'

/-- The iteration keeps the solutions, feasible or not. -/
theorem PivotStep.sat_iff (hf : d.Feasible z) (h : PivotStep z d e l d') (x : Assignment) :
    d'.Sat x ↔ d.Sat x := by
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨d'', hpiv', -, hsat, -⟩ := simplexPivot_step hf hz he hl
  rw [hpiv] at hpiv'
  cases hpiv'
  exact hsat x

/-- **The constants of one iteration.** The new row of the entering variable
has a non-negative constant, the length of the step; the objective row is
still there, and its constant grew by the step times the (positive)
coefficient of the entering variable. -/
theorem PivotStep.constants (hf : d.Feasible z) (h : PivotStep z d e l d') :
    ∃ rowz rowz' rowe', d[z]? = some rowz ∧ d'[z]? = some rowz' ∧ d'[e]? = some rowe' ∧
      0 < coeff rowz.varMapSum e ∧ 0 ≤ rowe'.constant ∧
      rowz'.constant = rowz.constant + coeff rowz.varMapSum e * rowe'.constant := by
  have hed := h.entering_not_mem hf.wellFormed
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨hlz, row, hrow, hcneg, hconst, -⟩ := ratioTest_eq_some hl
  have hc := getElem?_eq_some_coeff_of_coeff_ne_zero (Rat.ne_of_lt hcneg)
  have hze : z ≠ e := fun heq => hed (heq ▸ mem_of_getElem?_eq_some hz)
  obtain ⟨rowz', hz', hconst'⟩ := pivot_constant hrow hc hpiv hz hze (Ne.symm hlz)
  refine ⟨rowz, rowz', pivot.pivotEnteringRow l e row (coeff row.varMapSum e), hz, hz', ?_,
    coeff_pos_of_minKey?_filter_eq_some he, ?_, ?_⟩
  · rw [getElem?_of_pivot_eq_ok hrow hc hpiv, ite_eq_left rfl]
  · rw [pivotEnteringRow_constant]
    exact div_nonneg_of_pos hconst (by grind)
  · rw [hconst', pivotEnteringRow_constant]

/-- The objective value of the basic solution does not decrease. -/
theorem PivotStep.objective_le (hf : d.Feasible z) (h : PivotStep z d e l d') :
    d.extend (fun _ => 0) z ≤ d'.extend (fun _ => 0) z := by
  obtain ⟨rowz, rowz', rowe', hz, hz', -, hpos, hstep, hconst⟩ := h.constants hf
  rw [d.extend_zero_of_getElem?_eq_some hz, d'.extend_zero_of_getElem?_eq_some hz', hconst]
  have hgain := Rat.mul_nonneg (Rat.le_of_lt hpos) hstep
  grind

/-- **A degenerate iteration does not move the basic solution.** If the
objective value of the basic solution did not change, the step had length 0,
so the basic solution is the same point. -/
theorem PivotStep.extend_zero_eq (hf : d.Feasible z) (h : PivotStep z d e l d')
    (hobj : d'.extend (fun _ => 0) z = d.extend (fun _ => 0) z) :
    d'.extend (fun _ => 0) = d.extend (fun _ => 0) := by
  obtain ⟨rowz, rowz', rowe', hz, hz', he', hpos, -, hconst⟩ := h.constants hf
  rw [d.extend_zero_of_getElem?_eq_some hz, d'.extend_zero_of_getElem?_eq_some hz', hconst] at hobj
  have hstep : rowe'.constant = 0 := by grind
  refine Dict.eq_of_sat_of_agree hf.wellFormed
    ((h.sat_iff hf _).mp (Dict.sat_extend (h.feasible hf).wellFormed _))
    (Dict.sat_extend hf.wellFormed _) fun v hv => ?_
  rw [d.extend_zero_of_not_mem hv]
  by_cases hve : v = e
  · rw [hve, d'.extend_zero_of_getElem?_eq_some he', hstep]
  · exact d'.extend_zero_of_not_mem fun hv' =>
      ((h.mem_iff v).mp hv').elim hve fun hvd => hv hvd.1

end PivotStep

/-! ## Runs

A run is `n` consecutive pivoting iterations of the loop. It is given by the
dictionaries it visits, `D 0, …, D n`, and the variables `E k` and `L k` that
enter and leave at `D k`. Positions are numbers, so "the largest variable that
enters" and "the iteration where it leaves" can be named directly. -/

section Run

/-- `n` consecutive pivoting iterations of the loop of `simplexPivot`: it
visits `D 0, …, D n`, and at `D k` the variable `E k` enters and `L k`
leaves. Nothing is said about `D`, `E`, `L` beyond position `n`. For the
proofs of `Proofs/Bland.lean` and `Proofs/SimplexPivotTermination.lean`
only. -/
def IsRun (z : Var) (n : Nat) (D : Nat → Dict) (E L : Nat → Var) : Prop :=
  ∀ k, k < n → PivotStep z (D k) (E k) (L k) (D (k + 1))

variable {z : Var} {n : Nat} {D : Nat → Dict} {E L : Nat → Var}

/-- Every dictionary of a run from a feasible dictionary is feasible. -/
theorem IsRun.feasible (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {k : Nat} (hk : k ≤ n) :
    (D k).Feasible z := by
  induction k with
  | zero => exact hf
  | succ k ih => exact (hrun k (Nat.lt_of_succ_le hk)).feasible (ih (Nat.le_of_succ_le hk))

/-- Every dictionary of a run has the solutions of the first, feasible or
not. -/
theorem IsRun.sat_iff (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {k : Nat} (hk : k ≤ n)
    (x : Assignment) : (D k).Sat x ↔ (D 0).Sat x := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    exact ((hrun k (Nat.lt_of_succ_le hk)).sat_iff (hrun.feasible hf hk') x).trans (ih hk')

/-- The objective value of the basic solution does not decrease along a
run. -/
theorem IsRun.objective_le (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ n) :
    (D a).extend (fun _ => 0) z ≤ (D b).extend (fun _ => 0) z := by
  induction b with
  | zero =>
    rw [Nat.le_zero.mp hab]
    exact Rat.le_refl
  | succ b ih =>
    by_cases hlast : a = b + 1
    · rw [hlast]
      exact Rat.le_refl
    · exact Rat.le_trans (ih (by omega) (Nat.le_of_succ_le hb))
        ((hrun b (Nat.lt_of_succ_le hb)).objective_le (hrun.feasible hf (Nat.le_of_succ_le hb)))

/-- A basic variable stays basic for as long as it does not leave. -/
theorem IsRun.mem_of_mem (hrun : IsRun z n D E L) {v : Var} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ n) (hstay : ∀ k, a ≤ k → k < b → L k ≠ v) (hv : v ∈ D a) : v ∈ D b := by
  induction b with
  | zero =>
    rw [← Nat.le_zero.mp hab]
    exact hv
  | succ b ih =>
    by_cases hlast : a = b + 1
    · rw [← hlast]
      exact hv
    · have hab' : a ≤ b := by omega
      exact ((hrun b (Nat.lt_of_succ_le hb)).mem_iff v).mpr (Or.inr
        ⟨ih hab' (Nat.le_of_succ_le hb) (fun k hak hkb => hstay k hak (Nat.lt_succ_of_lt hkb)),
          Ne.symm (hstay b hab' (Nat.lt_succ_self b))⟩)

/-- A variable that is not basic stays so for as long as it does not enter. -/
theorem IsRun.not_mem_of_not_mem (hrun : IsRun z n D E L) {v : Var} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ n) (hstay : ∀ k, a ≤ k → k < b → E k ≠ v) (hv : v ∉ D a) : v ∉ D b := by
  induction b with
  | zero =>
    rw [← Nat.le_zero.mp hab]
    exact hv
  | succ b ih =>
    by_cases hlast : a = b + 1
    · rw [← hlast]
      exact hv
    · have hab' : a ≤ b := by omega
      intro hmem
      rcases ((hrun b (Nat.lt_of_succ_le hb)).mem_iff v).mp hmem with hve | ⟨hvb, -⟩
      · exact hstay b hab' (Nat.lt_succ_self b) hve.symm
      · exact ih hab' (Nat.le_of_succ_le hb)
          (fun k hak hkb => hstay k hak (Nat.lt_succ_of_lt hkb)) hvb

/-- A part of a run is a run: the `m` iterations from position `i` on. -/
theorem IsRun.shift (hrun : IsRun z n D E L) {i m : Nat} (h : i + m ≤ n) :
    IsRun z m (fun k => D (i + k)) (fun k => E (i + k)) (fun k => L (i + k)) :=
  fun k hk => hrun (i + k) (by omega)

/-- Among finitely many values of a sequence of numbers there is a largest.
It names the largest variable that enters during a run. -/
theorem exists_max_lt (f : Nat → Nat) {n : Nat} (hn : 0 < n) :
    ∃ q, q < n ∧ ∀ k, k < n → f k ≤ f q := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    by_cases h0 : n = 0
    · refine ⟨0, Nat.succ_pos n, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      rw [hk0]
      exact Nat.le_refl _
    · obtain ⟨q, hq, hmax⟩ := ih (Nat.pos_of_ne_zero h0)
      by_cases hle : f n ≤ f q
      · refine ⟨q, Nat.lt_succ_of_lt hq, fun k hk => ?_⟩
        by_cases hkn : k = n
        · rw [hkn]
          exact hle
        · exact hmax k (by omega)
      · refine ⟨n, Nat.lt_succ_self n, fun k hk => ?_⟩
        by_cases hkn : k = n
        · rw [hkn]
          exact Nat.le_refl _
        · have := hmax k (by omega)
          omega

end Run

/-! ## No basis occurs twice in a run

Suppose a run from a feasible dictionary comes back to its first basis. The
first and the last dictionary then have the same basic solution, so the
objective value did not change, so no iteration moved the basic solution.
Let `t` be the largest variable that enters during the run; it also leaves.
Compare the dictionary `D p` where `t` leaves (and `s` enters) with the
dictionary `D q` where `t` enters, by Bland's identity. This gives a variable
`r < t` whose row in `D p` limits `s` and has constant 0, so the ratio test
at `D p` would have preferred `r` to `t`. The module doc has the argument in
full. -/

section NoRepeat

variable {z : Var} {n : Nat} {D : Nat → Dict} {E L : Nat → Var}

/-- **A run does not come back to its first basis.** This is Bland's
argument; the comments of the proof are its steps, in the order of the module
doc. In the comments `t = E q` is the largest variable that enters, `p` is the
position where it leaves, `s = E p`, `c*` are the coefficients of the
objective row of `D q`, and `a_rs` is the coefficient of `s` in the row of `r`
in `D p`. -/
theorem IsRun.basis_ne (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) (hn : 0 < n) :
    ¬ ∀ v, v ∈ D 0 ↔ v ∈ D n := by
  intro hsame
  have hfk : ∀ k, k ≤ n → (D k).Feasible z := fun k hk => hrun.feasible hf hk
  have hsatk : ∀ k, k ≤ n → ∀ x, (D k).Sat x ↔ (D 0).Sat x := fun k hk => hrun.sat_iff hf hk
  -- the first and the last dictionary have the same basic solution
  have hends : (D 0).extend (fun _ => 0) = (D n).extend (fun _ => 0) :=
    Dict.extend_eq_of_sat_iff hf.wellFormed (hfk n (Nat.le_refl n)).wellFormed hsame
      (fun x => (hsatk n (Nat.le_refl n) x).symm) _
  -- so the objective value is the same at every position
  have hobj : ∀ k, k ≤ n → (D k).extend (fun _ => 0) z = (D 0).extend (fun _ => 0) z := by
    intro k hk
    have hlow := hrun.objective_le hf (Nat.zero_le k) hk
    have hhigh := hrun.objective_le hf hk (Nat.le_refl n)
    rw [← hends] at hhigh
    exact Rat.le_antisymm hhigh hlow
  -- so every iteration is degenerate, and the basic solution never moves
  have hbasic : ∀ k, k ≤ n → (D k).extend (fun _ => 0) = (D 0).extend (fun _ => 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      rw [← ih hk']
      exact (hrun k (Nat.lt_of_succ_le hk)).extend_zero_eq (hfk k hk')
        (by rw [hobj (k + 1) hk, hobj k hk'])
  -- `t = E q` is the largest variable that enters
  obtain ⟨q, hq, hmax⟩ := exists_max_lt E hn
  have hfq := hfk q (Nat.le_of_lt hq)
  have htq : E q ∉ D q := (hrun q hq).entering_not_mem hfq.wellFormed
  -- `t` also leaves, at some position `p`: otherwise it would be basic from
  -- `q + 1` to the end, hence at the start, hence at `q`
  obtain ⟨p, hp, hLp⟩ : ∃ p, p < n ∧ L p = E q := by
    apply Classical.byContradiction
    intro hno
    have hstay : ∀ k, k < n → L k ≠ E q := fun k hk hL => hno ⟨k, hk, hL⟩
    have hend : E q ∈ D n :=
      hrun.mem_of_mem (Nat.succ_le_of_lt hq) (Nat.le_refl n) (fun k _ hk => hstay k hk)
        (hrun q hq).entering_mem
    exact htq (hrun.mem_of_mem (Nat.zero_le q) (Nat.le_of_lt hq)
      (fun k _ hk => hstay k (Nat.lt_trans hk hq)) ((hsame _).mpr hend))
  have hfp := hfk p (Nat.le_of_lt hp)
  -- at `D p`: `s = E p` enters and `t` leaves
  obtain ⟨rowzp, hzp, hcs, -⟩ := (hrun p hp).entering
  obtain ⟨-, rowt, hrowt, hats, -, hmin⟩ := (hrun p hp).leaving
  -- at `D q`: `t` enters, and is the least improving variable
  obtain ⟨rowzq, hzq, hct, hleast⟩ := (hrun q hq).entering
  -- `s < t`
  have hst : E p < E q :=
    Nat.lt_of_le_of_ne (hmax p hp) fun heq =>
      (hrun p hp).entering_not_mem hfp.wellFormed (heq ▸ hLp ▸ (hrun p hp).leaving_mem)
  -- so `s` is not improving in `D q`
  have hcs' : coeff rowzq.varMapSum (E p) ≤ 0 :=
    Rat.not_lt.mp fun hpos => Nat.not_le_of_lt hst (hleast _ hpos)
  -- Bland's identity between the objective rows of `D p` and `D q`
  obtain ⟨r, hr⟩ := Dict.exists_mul_direction_pos hfp.wellFormed
    (fun x hx => (hsatk q (Nat.le_of_lt hq) x).mpr ((hsatk p (Nat.le_of_lt hp) x).mp hx))
    hzp hzq hcs
  cases hrp : (D p)[r]? with
  | none =>
    -- `r` is not basic in `D p`: its direction is 1 at `s` and 0 elsewhere
    rw [(D p).direction_of_not_mem _ (not_mem_of_getElem?_eq_none hrp)] at hr
    by_cases hrs : r = E p
    · rw [ite_eq_left hrs, Rat.mul_one, hrs] at hr
      exact Rat.not_lt.mpr hcs' hr
    · rw [ite_eq_right hrs, Rat.mul_zero] at hr
      exact Rat.lt_irrefl hr
  | some rowr =>
    -- `r` is basic in `D p`, and `c*_r * a_rs > 0`
    rw [(D p).direction_of_getElem?_eq_some _ hrp] at hr
    have hcr0 : coeff rowzq.varMapSum r ≠ 0 := by
      intro h0
      rw [h0, Rat.zero_mul] at hr
      exact Rat.lt_irrefl hr
    -- `r` is not basic in `D q`, so it is not `z`
    have hrq : r ∉ D q := hfq.wellFormed.not_mem_of_coeff_ne_zero hzq hcr0
    have hrz : r ≠ z := fun h => hrq (h ▸ mem_of_getElem?_eq_some hzq)
    -- `r` enters somewhere: otherwise it would be non-basic from `q` to the
    -- end, hence at the start, hence at `p`
    obtain ⟨k, hk, hEk⟩ : ∃ k, k < n ∧ E k = r := by
      apply Classical.byContradiction
      intro hno
      have hstay : ∀ k, k < n → E k ≠ r := fun k hk hE => hno ⟨k, hk, hE⟩
      have hend : r ∉ D n :=
        hrun.not_mem_of_not_mem (Nat.le_of_lt hq) (Nat.le_refl n) (fun k _ hk => hstay k hk) hrq
      exact hrun.not_mem_of_not_mem (Nat.zero_le p) (Nat.le_of_lt hp)
        (fun k _ hk => hstay k (Nat.lt_trans hk hp)) (fun h => hend ((hsame _).mp h))
        (mem_of_getElem?_eq_some hrp)
    have hrle : r ≤ E q := hEk ▸ hmax k hk
    -- `r ≠ t`: at `t` the product is negative
    have hrne : r ≠ E q := by
      intro heq
      rw [heq, ← hLp, hrowt] at hrp
      cases hrp
      rw [heq] at hr
      exact not_mul_pos_of_pos_of_neg hct hats hr
    -- so `r < t`, `r` is not improving in `D q`, and its row in `D p` limits `s`
    have hrlt : r < E q := Nat.lt_of_le_of_ne hrle hrne
    have hcr : coeff rowzq.varMapSum r ≤ 0 :=
      Rat.not_lt.mp fun hpos => Nat.not_le_of_lt hrlt (hleast _ hpos)
    obtain ⟨-, hars⟩ := neg_of_mul_pos_of_nonpos hr hcr
    -- the rows of `r` and of `t` in `D p` have constant 0: both variables are
    -- 0 in the basic solution, `r` because it is not basic in `D q` and `t`
    -- because it is not basic in `D (p + 1)`
    have hbr : rowr.constant = 0 := by
      rw [← (D p).extend_zero_of_getElem?_eq_some hrp, hbasic p (Nat.le_of_lt hp),
        ← hbasic q (Nat.le_of_lt hq)]
      exact (D q).extend_zero_of_not_mem hrq
    have hbt : rowt.constant = 0 := by
      rw [← (D p).extend_zero_of_getElem?_eq_some hrowt, hbasic p (Nat.le_of_lt hp),
        ← hbasic (p + 1) (Nat.succ_le_of_lt hp)]
      exact (D (p + 1)).extend_zero_of_not_mem ((hrun p hp).leaving_not_mem hfp.wellFormed)
    -- the ratios tie at 0, so the ratio test took the smaller variable
    have hLr : L p ≤ r :=
      (hmin r rowr hrz hrp hars (by rw [hbr]; exact Rat.le_refl)).2
        (by rw [hbr, hbt, Rat.div_def, Rat.div_def, Rat.zero_mul, Rat.zero_mul])
    exact Nat.not_le_of_lt hrlt (hLp ▸ hLr)

/-- **No basis occurs twice in a run** from a feasible dictionary: the part of
the run from position `i` to position `j` is a run from a feasible dictionary,
and `IsRun.basis_ne` applies to it. -/
theorem IsRun.basis_ne_of_lt (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {i j : Nat}
    (hij : i < j) (hj : j ≤ n) : ¬ ∀ v, v ∈ D i ↔ v ∈ D j := by
  intro hsame
  refine (hrun.shift (i := i) (m := j - i) (by omega)).basis_ne
    (hrun.feasible hf (by omega)) (by omega) fun v => ?_
  show v ∈ D (i + 0) ↔ v ∈ D (i + (j - i))
  rw [Nat.add_zero, (by omega : i + (j - i) = j)]
  exact hsame v

end NoRepeat

end Linear.Simplex
