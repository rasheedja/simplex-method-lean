import Linear.Simplex.Proofs.PhaseOneDefs
import Linear.Simplex.Proofs.SimplexPivot

/-!
# Phase two gives true answers

`optimizeFeasibleSystem fuel obj fs` answers `.optimal m` ("optimal, and `m`
holds the values of the variables"), `.unbounded` or an error. This file
proves that, started on a feasible system `fs` that phase one returned for the
constraints `cs`, the first two answers are true statements about `cs` over
non-negative variables, for every objective. It also proves that the only
error is running out of fuel when every key of the objective is a reserved id
or a variable of a constraint. And it takes `optimizeAllObjectives` apart,
which runs phase two once per objective.

## The main theorems

```
theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    NonnegSolution cs (assignmentOf m) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y

theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound

theorem optimizeFeasibleSystem_error (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel

theorem exists_dict_optimizeFeasibleSystem_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o
```

`NonnegSolution` and `FeasibleSystem.Represents` are defined in
`Proofs/PhaseOneDefs.lean`; `findFeasibleSolutionReserving_some` of
`Proofs/PhaseOne.lean` gives `fs.Represents reserved cs` for the system phase
one returns. With `findFeasibleSolution_some` the first two theorems say that
every answer of `findFeasibleSolution` followed by `optimizeFeasibleSystem` is
true, whatever the objective.

## The two hypotheses

* `h : fs.Represents reserved cs` says that `fs` is a faithful dictionary form
  of `cs`. It is all this file knows about phase one.
* `hkeys` says that every key of the objective is a reserved id or a variable
  of a constraint. Those are the ids `Represents.fresh` speaks of, so no key
  of the objective is a slack variable, an artificial variable or the
  objective variable `fs.objectiveVar`. Only the error theorem and the
  termination form take it.

The two theorems about answers need no hypothesis on the objective, because
phase two checks it first. It rejects, with an "impossible" error, an
objective that has a nonzero coefficient on a slack variable, an artificial
variable or the objective variable: such an id names no variable of the
problem, and an answer for that objective would say nothing about `cs`. So a
run that answered passed the check
(`fresh_of_optimizeFeasibleSystem_eq_ok`), and what the check decides is all
the proofs need. `hkeys` implies that the check passes
(`Represents.fresh_of_keys`).

The check is on coefficients, not on keys. A key with coefficient 0 passes on
any id: the term adds nothing to the objective row and nothing to a value of
the objective.

## What "optimal" says

The reported map `m` holds values of variables only: read as an assignment it
is 0 at `fs.objectiveVar` and at every slack and artificial variable. So
`assignmentOf m` is a `NonnegSolution` of `cs`, the notion the competitors `y`
are stated with, and that is what `optimizeFeasibleSystem_optimal` says.

## The errors

Phase two has one "impossible" error of its own, the check of the objective
(`optimizeFeasibleSystem_of_not_fresh`). Under `hkeys` it is not reached. The
three other "impossible" errors it can reach are inside `simplexPivot` and
`pivot`, and `simplexPivot_error` rules them out on a feasible dictionary that
has its objective row. On a system that phase one returned, the dictionary of
a run that passed the check is such a dictionary, with or without `hkeys`; so
the check is the only "impossible" error a caller of phase two can meet there.

`exists_dict_optimizeFeasibleSystem_ok` is the form the termination proof
uses, the companion of `exists_dict_findFeasibleSolutionReserving_ok`: phase
two makes one run of `simplexPivot`, on a feasible dictionary that has its
objective row and is fixed before the fuel is chosen, and it answers with
every fuel with which that run answers.

## How the proofs are organised

The solver maximises. `optimizeFeasibleSystem` builds an objective row, inserts
it into the dictionary of `fs` under `fs.objectiveVar`, runs `simplexPivot`
once and displays the last dictionary.

1. **The sign-normalised objective** (`evalLinear_signedObjective`): the
   objective for a maximisation, its negation for a minimisation. With
   `noWorse_iff` and `beats_iff` this is the only place where the two
   directions differ; no other proof splits on the constructor of the
   objective. It has coefficient 0 wherever the objective has
   (`coeff_signedObjective_eq_zero`).
2. **The objective row** is a `foldr` over the sign-normalised objective that
   replaces every basic variable by its row. Its value is the value of the
   objective (`value_phase2ObjectiveRow`, by `foldr_eq_add_evalLinear`), and it
   reads no basic variable and not the objective variable
   (`coeff_phase2ObjectiveRow_eq_zero`, by `foldr_induction`). For the
   objective variable this needs the objective to have coefficient 0 there.
3. **The dictionary phase two starts on**, from `Represents` and `hfresh`, the
   hypothesis that the objective has no nonzero coefficient on a slack
   variable, an artificial variable or the objective variable: it is feasible
   (`feasible_insert_phase2ObjectiveRow`); a feasible point of it satisfies the
   constraints and holds the objective value at the objective variable
   (`holds_of_feasiblePoint_phase2`); and every solution of the problem gives
   such a point (`exists_feasiblePoint_phase2`).
4. **`displayResults`**: the reported map, read as an assignment, is the basic
   solution of the last dictionary at every variable that is not a slack
   variable, an artificial variable or the objective variable, and 0 at those.
5. **The check of the objective** (`isEmpty_clashingTerms_iff`): it passes
   exactly when `hfresh` holds. The check and the lemmas of 2 and 3 speak of
   coefficients, not of keys, so a key with coefficient 0 on any id is
   harmless.
6. **`optimizeFeasibleSystem`, taken apart**: seven statements. Two say what
   it is on each side of the check, and they are the only place outside
   `Proofs/Fuel.lean` where `optimizeFeasibleSystem` is unfolded. One says
   that a run that answered passed the check. Four say which answer of the one
   run of `simplexPivot` gives which answer of phase two.
7. **The main theorems**: `simplexPivot_optimal`, `simplexPivot_unbounded` and
   `simplexPivot_error` on the start dictionary, carried to the problem by 3
   and 4. The two about answers have `hfresh` from the run, the other two from
   `hkeys`.
8. **`optimizeAllObjectives`** is a `mapM` of phase two followed by
   `postprocess`: each result comes from one objective pair, the results carry
   the original objectives in order, the run answers when phase two answers
   for every pair, and an error is an error of phase two for one pair.

## Conventions

As in `Proofs/PhaseOne.lean`: no lemma here is `@[simp]`, and an argument that
a hypothesis determines is implicit. `Rat` arithmetic is closed by `grind` or
a named `Rat.*` lemma. The lemmas about a `FeasibleSystem.Represents` are in
its namespace, to be used with dot notation.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The sign-normalised objective

The solver maximises `signedObjective obj`: the objective itself for a
maximisation, its negation for a minimisation. -/

section SignedObjective

/-- The sign-normalised objective has coefficient 0 wherever the objective
has: negating keeps a 0. A variable that the objective does not read, as a key
with coefficient 0 or as no key at all, is one the solver's objective does not
read either. -/
theorem coeff_signedObjective_eq_zero {obj : ObjectiveFunction} {v : Var}
    (h : coeff obj.objective v = 0) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) v = 0 := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective
  split
  · exact h
  · rw [coeff_map _ (fun c => -c) Rat.neg_zero, h]
    exact Rat.neg_zero

/-- The value of the sign-normalised objective: the objective's for a
maximisation, minus the objective's for a minimisation. So maximising it is
optimising the objective in its own direction. `noWorse_iff` and `beats_iff`
read `NoWorse` and `Beats` with the same `isMax`. -/
theorem evalLinear_signedObjective (obj : ObjectiveFunction) (x : Assignment) :
    evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
      = if isMax obj then obj.value x else -obj.value x := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective ObjectiveFunction.value
  split
  · rfl
  · exact evalLinear_map_neg _ _

end SignedObjective

/-! ## The phase-two objective row

`phase2ObjectiveRow obj d` is a `foldr` of `substitute d` over the
sign-normalised objective, started on the empty row. A step for the term
`c * v` adds `c` times the row of `v` when `v` is basic in `d`, and the term
itself otherwise. The first, second and last lemma of this section are the
only places where `phase2ObjectiveRow` and `substitute` are unfolded. -/

section ObjectiveRow

variable {d : Dict} {z b : Var} {obj : ObjectiveFunction}

/-- One step of the fold: the value of the row grows by the term's coefficient
times the value of its variable, read through the dictionary. `Dict.extend` is
"a basic variable off its row, any other variable off `x`", which is what the
two cases of `substitute` do. -/
theorem value_phase2ObjectiveRow_substitute (d : Dict) (x : Assignment) (v : Var)
    (c : SimplexNum) (acc : DictValue) :
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d v c acc).value x
      = acc.value x + c * d.extend x v := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.substitute
  cases h : d[v]? with
  | none =>
    simp only [DictValue.value, d.extend_of_getElem?_eq_none x h]
    -- the solver writes the sum as a `fun`; the library lemma is about `(· + ·)`
    rw [show (fun new old : SimplexNum => new + old) = (· + ·) from rfl, evalLinear_insertWith_add]
    grind
  | some row =>
    simp only [DictValue.value, d.extend_of_getElem?_eq_some x h, evalLinear_combineVarLitMapSums,
      evalLinear_map_mul_right]
    grind

/-- **The value of the phase-two objective row** at any assignment: the
sign-normalised objective, with every basic variable read off its row. There
is no hypothesis. -/
theorem value_phase2ObjectiveRow (obj : ObjectiveFunction) (d : Dict) (x : Assignment) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj)
          (d.extend x) := by
  have hfold := foldr_eq_add_evalLinear
    (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj)
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d) { varMapSum := ∅, constant := 0 }
    (fun row => row.value x) (d.extend x) (value_phase2ObjectiveRow_substitute d x)
  simpa only [DictValue.value, optimizeFeasibleSystem.phase2ObjectiveRow, evalLinear_empty,
    Rat.zero_add] using hfold

/-- **At a solution of the other rows the row has the objective's value.** The
objective must have coefficient 0 at `z`: the row of `z` in `d`, if there is
one, is not among the equations `x` solves. -/
theorem value_phase2ObjectiveRow_of_sat (hz : coeff obj.objective z = 0) {x : Assignment}
    (hs : Dict.Sat (d.erase z) x) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x := by
  rw [value_phase2ObjectiveRow]
  refine evalLinear_congr _ _ _ fun v hv => ?_
  have hvz : v ≠ z := fun e => hv (e ▸ coeff_signedObjective_eq_zero hz)
  cases h : d[v]? with
  | none => exact d.extend_of_getElem?_eq_none x h
  | some row =>
    rw [d.extend_of_getElem?_eq_some x h]
    exact ((Dict.sat_erase_iff d z x).mp hs v row h hvz).symm

/-- **The row does not read `b`** when no row of the dictionary reads `b` and
`b` is basic or has coefficient 0 in the objective. It has two uses: `b` a
basic variable of a well-formed dictionary, and `b` the objective variable. -/
theorem coeff_phase2ObjectiveRow_eq_zero (obj : ObjectiveFunction)
    (hrow : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum b = 0)
    (hb : b ∈ d ∨ coeff obj.objective b = 0) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum b = 0 := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow
  refine foldr_induction _ _ _ (fun acc : DictValue => coeff acc.varMapSum b = 0) (coeff_empty b)
    fun v c acc hv hacc => ?_
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.substitute
  cases h : d[v]? with
  | none =>
    -- a term of a non-basic variable `v` adds its coefficient `c` to the coefficient of `v`;
    -- `v` is not `b`, or `c` is 0
    have hadd : (if v = b then c else 0) = 0 := by
      split
      · next e =>
        rcases hb with hb | hb
        · exact absurd (e ▸ hb) (not_mem_of_getElem?_eq_none h)
        · rw [← coeff_of_getElem?_eq_some hv, e]
          exact coeff_signedObjective_eq_zero hb
      · rfl
    dsimp only
    rw [show (fun new old : SimplexNum => new + old) = (· + ·) from rfl, coeff_insertWith_add,
      hacc, hadd]
    exact Rat.add_zero 0
  | some row =>
    -- a term of a basic variable adds a multiple of its row, which does not read `b`
    dsimp only
    rw [coeff_combineVarLitMapSums, coeff_map _ (fun c' => c' * c) (Rat.zero_mul c), hacc,
      hrow v row h, Rat.zero_mul]
    exact Rat.add_zero 0

end ObjectiveRow

/-! ## The dictionary phase two starts on

`fs.dict.insert fs.objectiveVar (phase2ObjectiveRow obj fs.dict)`: the
dictionary phase one returned, with the phase-two objective row under the
objective variable. If `fs.dict` still has the phase-one objective row there,
the insertion replaces it; nothing below depends on whether it does. -/

section Start

variable {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
  {obj : ObjectiveFunction}

/-- An objective whose keys are reserved or are keys of a constraint has no
nonzero coefficient on an id that phase one allocated. This is where `hkeys`
meets `Represents.fresh`; the lemmas below ask for the conclusion, which is
also what the check of `optimizeFeasibleSystem` decides
(`isEmpty_clashingTerms_iff`). It speaks of coefficients and not of keys: a key
with coefficient 0 passes the check. -/
theorem FeasibleSystem.Represents.fresh_of_keys (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar :=
  fun v hv => h.fresh v (hkeys v (mem_of_coeff_ne_zero hv))

/-- **The dictionary phase two starts on is feasible.** It also has its
objective row, by `TreeMap.mem_insert_self`; the two together are what
`simplexPivot_error` asks for. -/
theorem FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
    (h : fs.Represents reserved cs)
    (hfresh : ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) :
    Dict.Feasible fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) :=
  h.feasible.insert_objective
    (fun b hb => coeff_phase2ObjectiveRow_eq_zero obj
      (fun v row hv => h.feasible.wellFormed v row hv b hb) (Or.inl hb))
    (coeff_phase2ObjectiveRow_eq_zero obj h.coeff_objective_eq_zero
      (Or.inr (Decidable.of_not_not fun hne => (hfresh _ hne).2.2 rfl)))
    h.coeff_objective_eq_zero

/-- **From the dictionary to the problem.** A feasible point of the dictionary
phase two starts on satisfies the constraints, and its objective variable
holds the value of the sign-normalised objective. -/
theorem FeasibleSystem.Represents.holds_of_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hfresh : ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar)
    {x : Assignment}
    (hx : Dict.FeasiblePoint fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) x) :
    (∀ c ∈ cs, c.Holds x) ∧
      x fs.objectiveVar
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x := by
  obtain ⟨hz, hs⟩ := (Dict.sat_insert_iff _ _ _ _).mp hx.sat
  exact ⟨h.restrict x ⟨hs, fun v hv => hx.nonneg hv⟩,
    hz.trans (value_phase2ObjectiveRow_of_sat
      (Decidable.of_not_not fun hne => (hfresh _ hne).2.2 rfl) hs)⟩

/-- **From the problem to the dictionary.** Every solution of the problem is,
off the fresh ids, a feasible point of the dictionary phase two starts on,
whose objective variable holds the value of the sign-normalised objective at
the solution. -/
theorem FeasibleSystem.Represents.exists_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hfresh : ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar)
    {y : Assignment} (hy : NonnegSolution cs y) :
    ∃ x, Dict.FeasiblePoint fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) x ∧
      x fs.objectiveVar
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) y := by
  -- `x₀` solves the rows other than the objective's and agrees with `y` off the fresh ids
  obtain ⟨x₀, hx₀, hagree⟩ := h.extend y hy
  have hz : coeff obj.objective fs.objectiveVar = 0 :=
    Decidable.of_not_not fun hne => (hfresh _ hne).2.2 rfl
  have hself : coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict).varMapSum
      fs.objectiveVar = 0 :=
    coeff_phase2ObjectiveRow_eq_zero obj h.coeff_objective_eq_zero (Or.inr hz)
  have hobj : evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x₀
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) y :=
    evalLinear_congr _ x₀ y fun v hv => by
      obtain ⟨h1, h2, h3⟩ := hfresh v fun h0 => hv (coeff_signedObjective_eq_zero h0)
      exact hagree v h1 h2 h3
  -- the point: `x₀`, with the value of the objective row at the objective variable
  refine ⟨fun v => if v = fs.objectiveVar
      then (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict).value x₀ else x₀ v,
    ⟨?_, fun v hv => ?_⟩, ?_⟩
  · rw [Dict.sat_insert_iff]
    refine ⟨?_, (Dict.sat_erase_iff _ _ _).mpr fun w r hw hwz => ?_⟩
    · rw [DictValue.value_update_of_coeff_eq_zero _ x₀ _ _ hself]
      simp only [↓reduceIte]
    · rw [DictValue.value_update_of_coeff_eq_zero r x₀ _ _ (h.coeff_objective_eq_zero w r hw)]
      simp only [hwz, ↓reduceIte]
      exact (Dict.sat_erase_iff _ _ _).mp hx₀.sat w r hw hwz
  · simp only [hv, ↓reduceIte]
    exact hx₀.nonneg hv
  · simp only [↓reduceIte]
    rw [value_phase2ObjectiveRow_of_sat hz hx₀.sat, hobj]

end Start

/-! ## `displayResults` -/

section Display

/-- **What `displayResults` reports**, read as an assignment: 0 at the
objective variable and at a slack or artificial variable, the basic solution
of the dictionary elsewhere. This is the only place where `displayResults` is
unfolded. -/
theorem exists_displayResults_eq_optimal (slack art : List Var) (z : Var) (d : Dict) :
    ∃ m, optimizeFeasibleSystem.displayResults slack art z d = .optimal m ∧
      ∀ v, assignmentOf m v
        = if v = z ∨ v ∈ slack ∨ v ∈ art then 0 else d.extend (fun _ => 0) v := by
  refine ⟨_, rfl, fun v => ?_⟩
  rw [assignmentOf_eq_coeff, coeff_eq_getElem?_getD, TreeMap.getElem?_map, getElem?_withoutKeys]
  have hmem : v ∈ (TreeSet.ofList (z :: slack ++ art) : TreeSet Var) ↔
      v = z ∨ v ∈ slack ∨ v ∈ art := by
    rw [mem_ofList_iff, List.cons_append, List.mem_cons, List.mem_append]
  by_cases hS : v = z ∨ v ∈ slack ∨ v ∈ art
  · rw [ite_eq_left (hmem.mpr hS), ite_eq_left hS]
    rfl
  · rw [ite_eq_right (fun hm => hS (hmem.mp hm)), ite_eq_right hS, Dict.extend_zero]
    cases d[v]? <;> rfl

end Display

/-! ## The check of the objective -/

section Check

/-- **What the check of `optimizeFeasibleSystem` decides**: the objective has
no term with a nonzero coefficient on a slack variable, an artificial variable
or the objective variable exactly when every variable it has a nonzero
coefficient at is none of them. This is the only place where `clashingTerms`
is unfolded. -/
theorem isEmpty_clashingTerms_iff (obj : ObjectiveFunction) (slack art : List Var) (z : Var) :
    (optimizeFeasibleSystem.clashingTerms obj slack art z).isEmpty = true ↔
      ∀ v, coeff obj.objective v ≠ 0 → v ∉ slack ∧ v ∉ art ∧ v ≠ z := by
  rw [TreeMap.isEmpty_iff_forall_not_mem]
  refine forall_congr' fun v => ?_
  -- `v` is a key of the clashing terms when it is one of the ids and its coefficient is not 0
  have hmem : v ∈ optimizeFeasibleSystem.clashingTerms obj slack art z ↔
      (v = z ∨ v ∈ slack ∨ v ∈ art) ∧ coeff obj.objective v ≠ 0 := by
    have hset : v ∈ (TreeSet.ofList (z :: slack ++ art) : TreeSet Var) ↔
        v = z ∨ v ∈ slack ∨ v ∈ art := by
      rw [mem_ofList_iff, List.cons_append, List.mem_cons, List.mem_append]
    rw [optimizeFeasibleSystem.clashingTerms, TreeMap.mem_iff_isSome_getElem?,
      TreeMap.getElem?_filter', getElem?_restrictKeys, coeff_eq_getElem?_getD]
    by_cases hS : v = z ∨ v ∈ slack ∨ v ∈ art
    · rw [ite_eq_left (hset.mpr hS)]
      cases obj.objective[v]? with
      | none => simp only [Option.filter_none, Option.isSome_none, Bool.false_eq_true,
          Option.getD_none, ne_eq, not_true_eq_false, and_false]
      | some c =>
        by_cases hc : c = 0
        · simp only [Option.filter, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            Option.isSome_none, Option.getD_some, ne_eq, not_true_eq_false, and_false]
        · simp only [Option.filter, bne_iff_ne, ne_eq, hc, not_false_eq_true, ↓reduceIte,
            Option.isSome_some, Option.getD_some, hS, and_self]
    · rw [ite_eq_right (fun hm => hS (hset.mp hm))]
      simp only [Option.filter_none, Option.isSome_none, Bool.false_eq_true, hS, false_and]
  rw [hmem]
  constructor
  · exact fun hn hv => ⟨fun hs => hn ⟨Or.inr (Or.inl hs), hv⟩,
      fun ha => hn ⟨Or.inr (Or.inr ha), hv⟩, fun e => hn ⟨Or.inl e, hv⟩⟩
  · rintro hf ⟨e | hs | ha, hv⟩
    · exact (hf hv).2.2 e
    · exact (hf hv).1 hs
    · exact (hf hv).2.1 ha

end Check

/-! ## `optimizeFeasibleSystem`, taken apart

It is the check of the objective, then one run of `simplexPivot` on the start
dictionary and a `pure`. The first two statements say what it is on each side
of the check, and they are the only place outside `Proofs/Fuel.lean` where it
is unfolded. The third says that a run that answered passed the check, and
the last four say which answer of the run gives which answer of phase two. -/

section Inversion

variable {fuel : Nat} {obj : ObjectiveFunction} {fs : FeasibleSystem}

/-- When the objective has a nonzero coefficient on an id that phase one
allocated, phase two reports the "impossible" error, whatever the fuel. -/
theorem optimizeFeasibleSystem_of_not_fresh
    (hn : ¬ ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) :
    optimizeFeasibleSystem fuel obj fs
      = .error (.impossible
          "optimizeFeasibleSystem: The objective has a nonzero coefficient on a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables.") := by
  have hc : (optimizeFeasibleSystem.clashingTerms obj fs.slackVars fs.artificialVars
      fs.objectiveVar).isEmpty = false :=
    Bool.eq_false_iff.mpr fun he => hn ((isEmpty_clashingTerms_iff _ _ _ _).mp he)
  unfold optimizeFeasibleSystem
  rw [hc]
  rfl

/-- When the objective has no nonzero coefficient on an id that phase one
allocated, phase two is its one run of `simplexPivot`, displayed. -/
theorem optimizeFeasibleSystem_of_fresh
    (hfresh : ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) :
    optimizeFeasibleSystem fuel obj fs
      = simplexPivot fuel fs.objectiveVar
            (fs.dict.insert fs.objectiveVar
              (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) >>=
        fun mResult =>
          match mResult with
          | none => pure .unbounded
          | some resultDict =>
            pure (optimizeFeasibleSystem.displayResults fs.slackVars fs.artificialVars
              fs.objectiveVar resultDict) := by
  have hc := (isEmpty_clashingTerms_iff _ _ _ _).mpr hfresh
  unfold optimizeFeasibleSystem
  rw [hc]
  rfl

/-- A run of phase two that answers passed the check: the objective has no
nonzero coefficient on an id that phase one allocated. -/
theorem fresh_of_optimizeFeasibleSystem_eq_ok {o : OptimisationOutcome}
    (h : optimizeFeasibleSystem fuel obj fs = .ok o) :
    ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar := by
  refine Classical.byContradiction fun hn => ?_
  rw [optimizeFeasibleSystem_of_not_fresh hn] at h
  cases h

/-- "Unbounded" is the answer `none` of the one run of `simplexPivot`, after
the check. -/
theorem optimizeFeasibleSystem_eq_ok_unbounded :
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded ↔
      (∀ v, coeff obj.objective v ≠ 0 →
        v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) ∧
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .ok none := by
  constructor
  · intro h
    have hfresh := fresh_of_optimizeFeasibleSystem_eq_ok h
    rw [optimizeFeasibleSystem_of_fresh hfresh] at h
    obtain ⟨r, hr, hrest⟩ := bind_eq_ok.mp h
    cases r with
    | none => exact ⟨hfresh, hr⟩
    | some d' =>
      -- a displayed dictionary is "optimal", never "unbounded"
      obtain ⟨m, hm, -⟩ := exists_displayResults_eq_optimal fs.slackVars fs.artificialVars
        fs.objectiveVar d'
      cases hm.symm.trans (pure_eq_ok.mp hrest)
  · rintro ⟨hfresh, h⟩
    rw [optimizeFeasibleSystem_of_fresh hfresh, h]
    rfl

/-- "Optimal" is the answer `some d'` of the one run of `simplexPivot`,
displayed, after the check. -/
theorem optimizeFeasibleSystem_eq_ok_optimal {m : VarLitMap} :
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) ↔
      (∀ v, coeff obj.objective v ≠ 0 →
        v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) ∧
      ∃ d', simplexPivot fuel fs.objectiveVar
          (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
          = .ok (some d') ∧
        optimizeFeasibleSystem.displayResults fs.slackVars fs.artificialVars fs.objectiveVar d'
          = .optimal m := by
  constructor
  · intro h
    have hfresh := fresh_of_optimizeFeasibleSystem_eq_ok h
    rw [optimizeFeasibleSystem_of_fresh hfresh] at h
    obtain ⟨r, hr, hrest⟩ := bind_eq_ok.mp h
    cases r with
    | none => cases pure_eq_ok.mp hrest
    | some d' => exact ⟨hfresh, d', hr, pure_eq_ok.mp hrest⟩
  · rintro ⟨hfresh, d', hr, hd⟩
    rw [optimizeFeasibleSystem_of_fresh hfresh, hr, ← hd]
    rfl

/-- After the check, phase two answers whenever its one run of `simplexPivot`
answers: it adds no other failure of its own. -/
theorem optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok
    (hfresh : ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar)
    {r : Option Dict}
    (h : simplexPivot fuel fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
      = .ok r) :
    ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o := by
  rw [optimizeFeasibleSystem_of_fresh hfresh, h]
  cases r with
  | none => exact ⟨_, rfl⟩
  | some d' => exact ⟨_, rfl⟩

/-- After the check, an error of phase two is the error of its one run of
`simplexPivot`. The check is the only "impossible" error of phase two's
own. -/
theorem optimizeFeasibleSystem_eq_error
    (hfresh : ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar)
    {err : SolverError} :
    optimizeFeasibleSystem fuel obj fs = .error err ↔
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .error err := by
  rw [optimizeFeasibleSystem_of_fresh hfresh]
  constructor
  · intro h
    rcases bind_eq_error.mp h with h | ⟨r, -, hr⟩
    · exact h
    · cases r <;> cases hr
  · intro h
    rw [h]
    rfl

end Inversion

/-! ## The main theorems

Each applies one theorem of `Proofs/SimplexPivot.lean` to the start
dictionary, which is feasible, and carries the result to the constraints with
the lemmas about `Represents` above. -/

section Main

variable {fuel : Nat} {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
  {obj : ObjectiveFunction}

/-- **"Optimal" is true.** The reported map, read as an assignment, is a
solution of the problem, non-negative at every variable, and is no worse for
the objective than every solution of the problem. -/
theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    NonnegSolution cs (assignmentOf m) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y := by
  obtain ⟨hfresh, d', hsp, hdisp⟩ := optimizeFeasibleSystem_eq_ok_optimal.mp hrun
  obtain ⟨m', hm', hread⟩ := exists_displayResults_eq_optimal fs.slackVars fs.artificialVars
    fs.objectiveVar d'
  obtain rfl : m' = m := OptimisationOutcome.optimal.inj (hm'.symm.trans hdisp)
  -- the basic solution of the last dictionary is a feasible point of the start dictionary,
  -- and no feasible point has a larger objective variable
  obtain ⟨rowz', -, -, -, hpoint, hval, hbound⟩ :=
    simplexPivot_optimal (h.feasible_insert_phase2ObjectiveRow hfresh) hsp
  obtain ⟨hcs, hz⟩ := h.holds_of_feasiblePoint_phase2 hfresh hpoint
  -- the reported map is that basic solution off the fresh ids
  have hagree : ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar →
      assignmentOf m' v = d'.extend (fun _ => 0) v := fun v h1 h2 h3 => by
    rw [hread v, ite_eq_right (not_or.mpr ⟨h3, not_or.mpr ⟨h1, h2⟩⟩)]
  refine ⟨⟨fun v => ?_, fun c hc => ?_⟩, fun y hy => ?_⟩
  · rw [hread v]
    split
    · exact Rat.le_refl
    · next hv => exact hpoint.nonneg fun e => hv (Or.inl e)
  · refine (holds_congr c _ _ fun v hv => ?_).mpr (hcs c hc)
    obtain ⟨h1, h2, h3⟩ := h.fresh v (Or.inr ⟨c, hc, hv⟩)
    exact hagree v h1 h2 h3
  · have hvalm : obj.value (assignmentOf m') = obj.value (d'.extend (fun _ => 0)) :=
      evalLinear_congr _ _ _ fun v hv => by
        obtain ⟨h1, h2, h3⟩ := hfresh v hv
        exact hagree v h1 h2 h3
    obtain ⟨x, hx, hxz⟩ := h.exists_feasiblePoint_phase2 hfresh hy
    have hb := hbound x hx
    rw [hxz, ← hval, hz, evalLinear_signedObjective, evalLinear_signedObjective, ← hvalm] at hb
    rw [noWorse_iff]
    by_cases hmax : isMax obj = true
    · rw [ite_eq_left hmax, ite_eq_left hmax] at hb
      rw [ite_eq_left hmax]
      exact hb
    · rw [ite_eq_right hmax, ite_eq_right hmax] at hb
      rw [ite_eq_right hmax]
      exact Rat.neg_le_neg_iff.mp hb

/-- **"Unbounded" is true.** Solutions of the problem beat every bound. -/
theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound := by
  obtain ⟨hfresh, hsp⟩ := optimizeFeasibleSystem_eq_ok_unbounded.mp hrun
  obtain ⟨y, hy, hlt⟩ := simplexPivot_unbounded (h.feasible_insert_phase2ObjectiveRow hfresh) hsp
    (if isMax obj then bound else -bound)
  obtain ⟨hcs, hz⟩ := h.holds_of_feasiblePoint_phase2 hfresh hy
  -- `y` has no sign condition at the objective variable; set it to 0 there, which neither
  -- the constraints nor the objective see
  refine ⟨fun v => if v = fs.objectiveVar then 0 else y v, ⟨fun v => ?_, fun c hc => ?_⟩, ?_⟩
  · by_cases hv : v = fs.objectiveVar
    · simp only [hv, ↓reduceIte]
      exact Rat.le_refl
    · simp only [hv, ↓reduceIte]
      exact hy.nonneg hv
  · refine (holds_congr c _ _ fun v hv => ?_).mpr (hcs c hc)
    exact ite_eq_right (h.fresh v (Or.inr ⟨c, hc, hv⟩)).2.2
  · have hval : obj.value (fun v => if v = fs.objectiveVar then 0 else y v) = obj.value y :=
      evalLinear_congr _ _ _ fun v hv => ite_eq_right (hfresh v hv).2.2
    rw [hz, evalLinear_signedObjective] at hlt
    rw [beats_iff, hval]
    by_cases hmax : isMax obj = true
    · rw [ite_eq_left hmax, ite_eq_left hmax] at hlt
      rw [ite_eq_left hmax]
      exact hlt
    · rw [ite_eq_right hmax, ite_eq_right hmax] at hlt
      rw [ite_eq_right hmax]
      exact Rat.neg_lt_neg_iff.mp hlt

/-- **The only error of phase two is running out of fuel.** The "impossible"
errors of `simplexPivot` and `pivot` are not reached: the start dictionary is
feasible and has its objective row. -/
theorem optimizeFeasibleSystem_error (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel :=
  simplexPivot_error (h.feasible_insert_phase2ObjectiveRow (h.fresh_of_keys hkeys))
    TreeMap.mem_insert_self ((optimizeFeasibleSystem_eq_error (h.fresh_of_keys hkeys)).mp hrun)

/-- **Phase two answers with every fuel with which its one run of
`simplexPivot` answers.** The dictionary of that run is feasible, has its
objective row, and is fixed by the feasible system and the objective before
the fuel is chosen. This is the form the termination proof uses; compare
`exists_dict_findFeasibleSolutionReserving_ok`. -/
theorem exists_dict_optimizeFeasibleSystem_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o :=
  ⟨fs.objectiveVar, _, h.feasible_insert_phase2ObjectiveRow (h.fresh_of_keys hkeys),
    TreeMap.mem_insert_self,
    fun _ ⟨_, hr⟩ => optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok (h.fresh_of_keys hkeys) hr⟩

end Main

/-! ## `optimizeAllObjectives`: one result per objective pair

A `mapM` of `optimizeOne` over the pairs (original objective, transformed
objective). `optimizeOne` runs phase two for the transformed objective and
postprocesses the outcome. These five statements are the only place outside
`Proofs/Fuel.lean` where the two are unfolded. -/

section AllObjectives

variable {fuel : Nat} {vars : TreeSet Var} {ts : List VarTransform} {fs : FeasibleSystem}
  {pairs : List (ObjectiveFunction × ObjectiveFunction)} {rs : List ObjectiveResult}

/-- One result, traced back: the original objective of the pair, and the
outcome of phase two for the transformed objective, postprocessed. -/
theorem optimizeOne_eq_ok {pair : ObjectiveFunction × ObjectiveFunction} {r : ObjectiveResult} :
    optimizeAllObjectives.optimizeOne fuel vars ts fs pair = .ok r ↔
      ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
        r = { objectiveFunction := pair.1, outcome := postprocess vars ts outcome } := by
  obtain ⟨obj, tObj⟩ := pair
  unfold optimizeAllObjectives.optimizeOne
  constructor
  · intro h
    obtain ⟨outcome, ho, hr⟩ := bind_eq_ok.mp h
    exact ⟨outcome, ho, (pure_eq_ok.mp hr).symm⟩
  · rintro ⟨outcome, ho, rfl⟩
    dsimp only at ho ⊢
    rw [ho]
    rfl

/-- Every result of a successful run comes from one of the pairs. -/
theorem exists_of_mem_of_optimizeAllObjectives_eq_ok
    (h : optimizeAllObjectives fuel vars ts fs pairs = .ok rs) {r : ObjectiveResult}
    (hr : r ∈ rs) :
    ∃ pair ∈ pairs, ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
      r = { objectiveFunction := pair.1, outcome := postprocess vars ts outcome } := by
  unfold optimizeAllObjectives at h
  obtain ⟨pair, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok h hr
  exact ⟨pair, hpair, optimizeOne_eq_ok.mp hone⟩

/-- The results of a successful run carry the original objectives of the
pairs, in order. -/
theorem map_objectiveFunction_of_optimizeAllObjectives_eq_ok
    (h : optimizeAllObjectives fuel vars ts fs pairs = .ok rs) :
    rs.map (·.objectiveFunction) = pairs.map Prod.fst := by
  unfold optimizeAllObjectives at h
  exact map_of_mapM_eq_ok (g := (·.objectiveFunction)) (g' := Prod.fst)
    (fun pair r hr => by
      obtain ⟨outcome, -, rfl⟩ := optimizeOne_eq_ok.mp hr
      rfl) h

/-- The run answers when phase two answers for every pair, all with the same
fuel. -/
theorem optimizeAllObjectives_eq_ok_of_forall
    (h : ∀ pair ∈ pairs, ∃ o, optimizeFeasibleSystem fuel pair.2 fs = .ok o) :
    ∃ rs, optimizeAllObjectives fuel vars ts fs pairs = .ok rs := by
  unfold optimizeAllObjectives
  exact mapM_eq_ok_of_forall fun pair hpair =>
    let ⟨o, ho⟩ := h pair hpair
    ⟨_, optimizeOne_eq_ok.mpr ⟨o, ho, rfl⟩⟩

/-- An error of the run is the error of phase two for one of the pairs:
`postprocess` cannot fail. -/
theorem exists_of_optimizeAllObjectives_eq_error {err : SolverError}
    (h : optimizeAllObjectives fuel vars ts fs pairs = .error err) :
    ∃ pair ∈ pairs, optimizeFeasibleSystem fuel pair.2 fs = .error err := by
  unfold optimizeAllObjectives at h
  obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_mapM_eq_error h
  refine ⟨(obj, tObj), hpair, ?_⟩
  unfold optimizeAllObjectives.optimizeOne at hone
  rcases bind_eq_error.mp hone with hone | ⟨outcome, -, hone⟩
  · exact hone
  · cases hone

end AllObjectives

end Linear.Simplex
