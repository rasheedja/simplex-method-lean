# Plan review, round 1: `proof/fuel`

**Verdict: changes needed.** Nothing in the plan is false. The changes are
additions to the `ExceptLemmas` list (point 6), a tighter item 2 (points 3
and 4), one missing function in item 1 (point 2) and a fixed statement for
item 6 (point 7).

Evidence is in `docs/process/proof-fuel/scratch/`:

- `Port.out`, `Prove.out`: the two scratch files compiled today against this
  branch (`nix develop -c lake build`, then `lake env lean <file>`).
- `PlanReview.lean` / `PlanReview.out`: every statement of the plan and every
  statement proposed below, proved inside `namespace Linear.Simplex` with
  `open Std` and `autoImplicit false`, importing the real
  `SpecTermination.lean`. Exit 0, no warnings, axioms at most `propext`,
  `Classical.choice`, `Quot.sound`.

## 1. The statements are true and the scratch proofs still compile

- `termination-spec/scratch/Port.lean`: exit 0, no warnings. Its `#eval`
  output and three `#print axioms` lines are unchanged.
- `port-two-phase/review-scratch/prove/Prove.lean`: exit 0, no warnings. Its
  output is identical to the committed `Prove.out`.
- `Refines` in the plan is the scratch definition, character for character.
  Nothing to "say so" about.
- Items 1 to 6 all hold as written (`PlanReview.lean`).

One thing to carry over with care: `Port.lean` proves `solve_fuelMonotone` and
`only_error_is_outOfFuel` against its own copies of `FuelMonotone` and
`Terminates` (namespace `TerminationReview`). I re-proved both against the
real definitions; the proofs go through unchanged once the copies are deleted.

**Change:** in "Sources", add: "`Port.lean` states its theorems against local
copies of `FuelMonotone`/`Terminates`; delete the copies and import
`SpecTermination.lean`."

## 2. Item 1 lists two theorems the scratch lacks, and omits one it has

- `findFeasibleSolution_refines` and `optimizeAllObjectives_refines` are in
  neither scratch file. Both are one-liners (in `PlanReview.lean`), so this is
  only a correction to "lift": they are new.
- `optimizeOne_refines` (for `optimizeAllObjectives.optimizeOne`) is in
  `Port.lean` but not in the plan's list. It takes fuel, and it is the one a
  termination proof needs most: each objective terminates with its own fuel,
  and the amounts are raised to a common one function by function.
  `optimizeAllObjectives_terminates` in `PlanReview.lean` does exactly this
  and uses `optimizeOne_refines`, not `optimizeAllObjectives_refines`.

**Change:** add `optimizeOne_refines` to item 1 (and so to item 2). Mark
`findFeasibleSolution_refines` and `optimizeAllObjectives_refines` as new.

## 3. `Refines` is the right notion; add its generic consequences

`Refines` composes through `>>=` and `mapM` with no case analysis on the error
(`Refines.bind`, `mapM_refines`), and it covers answers and `impossible`
errors in one statement, which is what item 5 needs. I see no better
candidate. It is not symmetric, and says nothing about `b` when `a` ran out
(`Refines (.error .outOfFuel) (.ok 0)` holds); the docstring should say so.

Item 2's fourteen statements are each one generic fact applied to an item 1
theorem. State the generic facts once:

```lean
theorem Refines.eq_ok {α : Type} {a b : Except SolverError α} (h : Refines a b) {r : α}
    (ha : a = .ok r) : b = .ok r

theorem Refines.eq_impossible {α : Type} {a b : Except SolverError α} (h : Refines a b)
    {m : String} (ha : a = .error (.impossible m)) : b = .error (.impossible m)

/-- The other direction: out of fuel with more fuel means out of fuel with less. -/
theorem Refines.eq_outOfFuel {α : Type} {a b : Except SolverError α} (h : Refines a b)
    (hb : b = .error .outOfFuel) : a = .error .outOfFuel
```

With these, `solve_fuelMonotone` is
`(twoPhaseSimplex_refines ..).eq_ok hr` after the rewrite, and `mapM_refines`
should be listed among the deliverables (it is in `Port.lean`; the plan's
`Fuel.lean` section does not name it or `Refines.refl`/`Refines.bind`).

**Change:** add the three lemmas above, `Refines.refl`, `Refines.bind` and
`mapM_refines` to the `Fuel.lean` list.

## 4. Cut: the per-function `impossible` forms of item 2

The `ok` forms are what later proofs will use: termination needs
`f fuel = .ok r → f fuel' = .ok r` to combine runs that each have their own
fuel (shown by `optimizeAllObjectives_terminates`). Keep one per fueled
function, `optimizeOne` included.

The `impossible` forms I would keep only for `twoPhaseSimplex` (the scratch's
`impossible_persists`). For the other functions nothing downstream is in
sight: item 5 is stated for `twoPhaseSimplex` only, soundness is about `ok`
results at a fixed fuel, and termination shows `ok` directly. If one is ever
wanted it is `(f_refines ..).eq_impossible h`. That removes seven theorems.

This is a judgment about proofs not yet written; the evidence is the shape of
`Sound`, `Terminates` and the one termination step I proved.

**Change:** item 2 becomes: "for each function of item 1,
`f fuel args = .ok r → f fuel' args = .ok r`; and for `twoPhaseSimplex` only,
the `impossible` form."

## 5. Optional addition: the answer does not depend on the fuel

```lean
theorem twoPhaseSimplex_ok_unique {fuel fuel' : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {r r' : SimplexResult}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .ok r)
    (h' : twoPhaseSimplex fuel' domainMap objs constraints = .ok r') : r = r'
```

No `fuel ≤ fuel'` hypothesis (`Nat.le_total`). Anything that picks "some fuel
that works" will want it. Not required by the plan's intention; six lines.

## 6. `ExceptLemmas`: what is missing

The plan's list is all elimination: from `_ = .ok b`, get the parts. That
serves soundness. Termination has to prove `_ = .ok _`, and for `mapM`,
`foldlM` and `mapAccumLM` that means an induction each time unless the
introduction forms are in the toolkit. The plan also leaves the "pointwise
statement" for `mapM` open; core 4.36 has no `List.Forall₂` (grep of the
toolchain's `Init` and `Std`), so it has to be chosen. Core has no `Except`
lemma for any of the below either; it has `List.mapM_nil`/`mapM_cons`,
`List.foldlM_nil`/`foldlM_cons`/`foldlM_append` only.

All statements below are proved in `PlanReview.lean`, generic in
`{ε : Type u} {α β : Type v}`.

**The plan's list, with exact statements** (the plan gives only the first):

```lean
theorem pure_eq (a : α) : (pure a : Except ε α) = .ok a            -- rfl
theorem throw_eq (e : ε) : (throw e : Except ε α) = .error e       -- rfl
theorem ok_bind (a : α) (f : α → Except ε β) : ((.ok a : Except ε α) >>= f) = f a
theorem error_bind (e : ε) (f : α → Except ε β) : ((.error e : Except ε α) >>= f) = .error e
theorem bind_eq_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b
theorem bind_eq_error {x : Except ε α} {f : α → Except ε β} {e : ε} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e
@[simp] theorem pure_eq_ok {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b
@[simp] theorem throw_ne_ok {e : ε} {b : α} : (throw e : Except ε α) ≠ .ok b
@[simp] theorem pure_ne_error {a : α} {e : ε} : (pure a : Except ε α) ≠ .error e
@[simp] theorem throw_eq_error {e e' : ε} : (throw e : Except ε α) = .error e' ↔ e = e'
theorem toOption_eq_some {x : Except ε α} {b : α} : x.toOption = some b ↔ x = .ok b
theorem foldlM_nil_eq_ok {f : β → α → Except ε β} {b r : β} :
    ([] : List α).foldlM f b = .ok r ↔ b = r
theorem foldlM_cons_eq_ok {f : β → α → Except ε β} {b r : β} {x : α} {xs : List α} :
    (x :: xs).foldlM f b = .ok r ↔ ∃ b', f b x = .ok b' ∧ xs.foldlM f b' = .ok r
```

`pure_eq` and `throw_eq` must not be `@[simp]`: they would rewrite the left
sides of the four `@[simp]` lemmas away.

**Missing, for `optimizeAllObjectives` (`mapM`):**

```lean
theorem mapM_nil_eq_ok {f : α → Except ε β} {ys : List β} :
    ([] : List α).mapM f = .ok ys ↔ ys = []
theorem mapM_cons_eq_ok {f : α → Except ε β} {x : α} {xs : List α} {ys : List β} :
    (x :: xs).mapM f = .ok ys ↔ ∃ y ys', f x = .ok y ∧ xs.mapM f = .ok ys' ∧ ys = y :: ys'
theorem length_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length
/-- The pointwise statement, by position. -/
theorem getElem_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    f xs[i] = .ok ys[i]
/-- Every output came from some input. -/
theorem exists_of_mem_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = .ok y
theorem map_of_mapM_eq_ok {δ : Type v} {f : α → Except ε β} {g : β → δ} {g' : α → δ}
    (hfg : ∀ x y, f x = .ok y → g y = g' x) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.map g = xs.map g'
/-- Introduction: if every step answers, so does the whole. -/
theorem mapM_eq_ok_of_forall {f : α → Except ε β} {xs : List α}
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys
theorem exists_of_mapM_eq_error {f : α → Except ε β} {xs : List α} {e : ε}
    (h : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e
```

Why each: `Sound.optimal`, `keys` and `unbounded` quantify
`∀ r ∈ result.objectiveResults`, which is `exists_of_mem_of_mapM_eq_ok`.
`Sound.objectives` is `map_of_mapM_eq_ok` (`Prove.lean` section 7 proves the
field with it). Termination is `mapM_eq_ok_of_forall`. The `cons` form and the
position form are the fallbacks. `exists_of_mapM_eq_error` is the least
needed; drop it if the list feels long.

**Missing, for `removeArtificialBasics` (`foldlM`):**

```lean
/-- What held at the start and is kept by every successful step holds of the result. -/
theorem foldlM_eq_ok_induction {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b r : β}
    (h : xs.foldlM f b = .ok r) (h0 : P b)
    (hstep : ∀ b x b', x ∈ xs → P b → f b x = .ok b' → P b') : P r
/-- If every step from a state satisfying `P` answers and keeps `P`, the fold answers. -/
theorem foldlM_eq_ok_of_forall {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b : β}
    (h0 : P b) (hstep : ∀ b x, x ∈ xs → P b → ∃ b', f b x = .ok b' ∧ P b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r
```

The first carries an invariant (same solutions, feasibility) through the
fold. The second is "`removeArtificialBasics` does not throw": `removeBasic`
throws on a nonzero artificial row, so success needs an invariant, which is
why `P` is in the statement. An invariant that depends on how far the fold has
got ("the artificials already processed are out of the basis") does not fit
either; for that, use `foldlM_cons_eq_ok` and induct, as `Prove.lean` would.

**Missing, for `systemWithArtificialVars` (`mapAccumLM`):** `MapLemmas.lean`
has the `nil`/`cons` iffs and the length, all elimination. The introduction
form is not there:

```lean
theorem mapAccumLM_eq_ok_of_forall {σ : Type v} {f : σ → α → Except ε (σ × β)} (P : σ → Prop)
    {xs : List α} {s : σ} (h0 : P s)
    (hstep : ∀ s x, x ∈ xs → P s → ∃ s' y, f s x = .ok (s', y) ∧ P s') :
    ∃ s' ys, mapAccumLM f s xs = .ok (s', ys) ∧ P s'
```

`toTableauRow` throws on `leq`/`geq` rows and on a basic variable missing from
its row, so its success depends on the input list, not the state; `P` can be
`fun _ => True` there and the `x ∈ xs` hypothesis does the work. Put it in
`MapLemmas.lean` next to the others, or in `ExceptLemmas.lean` with an import
of `MapLemmas`; the plan should say which.

**Missing, for `runPhaseOne` and `solve`:** nothing beyond the bind,
`pure`/`throw` lemmas above; `Prove.lean` section 5 goes through `runPhaseOne`
three ways with only `bind_eq_ok`, `pure_eq_ok`, `throw_ne_ok`. Two small
ones round out the set:

```lean
theorem toOption_eq_none {x : Except ε α} : x.toOption = none ↔ ∃ e, x = .error e
theorem eq_ok_or_eq_error (x : Except ε α) : (∃ a, x = .ok a) ∨ ∃ e, x = .error e
```

## 7. Item 6: fix the statement of the unfolding

"The one-step unfolding ... as an equation" leaves the statement open.
`Prove.lean`'s `simplexPivot_succ` ends in a `match` on `pivot ..`; ending in
the bind is shorter and lets `bind_eq_ok` take it apart:

```lean
theorem simplexPivot_succ (fuel : Nat) (v : Var) (d : Dict) :
    simplexPivot (fuel + 1) v d =
      match d[v]? with
      | none => .error (.impossible "simplexPivot: objective row missing from the dictionary")
      | some objectiveRow =>
        match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? with
        | none => .ok (some d)
        | some pivotNonBasicVar =>
          match simplexPivot.ratioTest v d pivotNonBasicVar with
          | none => .ok none
          | some pivotBasicVar =>
            pivot pivotBasicVar pivotNonBasicVar d >>= simplexPivot fuel v
```

and the four cases as conditional equations, which is what a proof rewrites
forwards with (two of them are in `Prove.lean` already):

```lean
theorem simplexPivot_succ_of_missing {fuel : Nat} {v : Var} {d : Dict} (h : d[v]? = none) :
    simplexPivot (fuel + 1) v d
      = .error (.impossible "simplexPivot: objective row missing from the dictionary")
theorem simplexPivot_succ_of_optimal {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    (h : d[v]? = some row)
    (hopt : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) :
    simplexPivot (fuel + 1) v d = .ok (some d)
theorem simplexPivot_succ_of_unbounded {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = none) :
    simplexPivot (fuel + 1) v d = .ok none
theorem simplexPivot_succ_of_pivot {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e l : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = some l) :
    simplexPivot (fuel + 1) v d = pivot l e d >>= simplexPivot fuel v
```

**Change:** replace item 6's second half with these five statements.

## 8. Small corrections to the plan's text

- "the three `Except` bind lemmas it says core lacks": `Prove.lean` has one
  bind inversion (`bind_eq_ok`) plus `pure_eq_ok` and `throw_ne_ok`, and two
  helpers (`ok_bind`, `bind_congr_ok`). `bind_congr_ok` and `mapM_congr_ok`
  are not needed once `Refines.eq_ok` exists; do not lift them.
- `Prove.lean` also has `getElem?_withoutKeys`, `mem_withoutKeys` and
  `minimumBy_mem`. These are already in `MapLemmas.lean`; do not lift them
  again.

## Nothing else to cut

Items 3, 4, 5 and the first half of 6 are needed as stated. The route of
`Prove.lean` section 4 (`simplexPivot_fuel_succ`, then induction on `≤`) is
the same result by a longer road; lift the `Refines` route only.
