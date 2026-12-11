import Linear.Simplex.Proofs.Sound
import Linear.Simplex.Proofs.SimplexPivotTermination

/-!
# No impossible state; the solver terminates, and is correct

`Proofs/Sound.lean` proves that every answer of the solver is true. This file
is about whether an answer is given. It proves three things: the only error
is running out of fuel; the solver answers every problem with some fuel; and
with that the solver is totally correct, which is `Correct solve` of
`SpecTermination.lean`.

## What is proved

```
theorem twoPhaseSimplex_error (h : twoPhaseSimplex fuel dm objs cs = .error err) :
    err = .outOfFuel

theorem terminates_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Terminates solve

theorem solve_correct_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Correct solve

theorem solve_terminates : Terminates solve

theorem solve_correct : Correct solve
```

* **The only error is running out of fuel** (`twoPhaseSimplex_error`), with
  no hypothesis. The solver has places that report an "impossible" error,
  where the Haskell calls `error`. No run, with any fuel, on any problem,
  reaches one. This is `only_error_is_outOfFuel` of `Proofs/Fuel.lean` without
  its hypothesis `Terminates solve`.
* **Termination, reduced to one statement about `simplexPivot`**
  (`terminates_of_simplexPivot`): if `simplexPivot` answers, with some fuel, on
  every feasible dictionary that has its objective row, then the solver
  answers every problem with some fuel. With `solve_sound` and
  `solve_fuelMonotone` that is total correctness, `Correct solve` of
  `SpecTermination.lean` (`solve_correct_of_simplexPivot`).
* **Termination and total correctness, with no hypothesis**
  (`solve_terminates`, `solve_correct`). The hypothesis of the two theorems
  above is proved: it is `simplexPivot_terminates` of
  `Proofs/SimplexPivotTermination.lean`. Each of the two results is one of
  the conditional theorems applied to it. Their statements are written with
  `Terminates` and `Correct` of `SpecTermination.lean` and with `solve`, and
  with no definition of a proof file.

## The hypothesis of the two conditional theorems

```
∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d → ∃ fuel r, simplexPivot fuel z d = .ok r
```

It says that the pivoting loop stops. That is what Bland's rule is for, and
`Proofs/Bland.lean` and `Proofs/SimplexPivotTermination.lean` prove it. The
two conditional theorems remain as the steps the proof goes through. The
hypothesis is written out in both statements, and not given a name, so that a
reader sees what each step assumes.

The hypothesis is written with three definitions of the proof files:
`Dict.Feasible` (`Proofs/Feasible.lean`), `Dict.WellFormed`
(`Proofs/Dict.lean`) and `coeff` (`Proofs/LinearExpr.lean`). A reader of the
two conditional theorems has to read those; they leave the statement when the
hypothesis is proved.

## What is not proved

How much fuel is enough. `Terminates` says that some amount of fuel gives an
answer, and `Correct` does not claim more. No theorem here bounds that amount
in terms of the problem, so nothing here is about running time. The one bound
in the proof is for one run of the pivoting loop
(`simplexPivot_terminates_of_varsBelow`: fuel `2 ^ N` when the variables of
the dictionary are below `N`), and it is a bound for the proof, not a cost.

## How the proofs are organised

Both proofs take the solver apart with `exists_reserved_twoPhaseSimplex_iff`
of `Proofs/Sound.lean` and cite the theorems of the phases.

* An error of the solver is an error of phase one
  (`findFeasibleSolutionReserving_error`) or of phase two for one objective
  (`optimizeFeasibleSystem_error`).
* For termination, each phase comes with a feasible dictionary that has its
  objective row and is fixed before the fuel is chosen, and the phase answers
  with every fuel with which `simplexPivot` answers on that dictionary
  (`exists_dict_findFeasibleSolutionReserving_ok`,
  `exists_dict_optimizeFeasibleSystem_ok`). Phase two makes exactly that run;
  phase one makes it when it needs artificial variables and otherwise answers
  without pivoting. The hypothesis gives each dictionary a fuel. There is one
  for phase one and one per objective; the largest of their fuels serves all
  of them (`exists_fuel_forall_mem`), because more fuel keeps an answer (the
  `_eq_ok_of_le` lemmas of `Proofs/Fuel.lean`).

## Conventions

As in `Proofs/PhaseOne.lean`: no lemma here is `@[simp]`, and an argument that
a hypothesis determines is implicit. This file adds no definition.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The only error is running out of fuel -/

section Error

/-- **The only error of the solver is running out of fuel.** No run, with any
fuel, on any problem, reaches a state the Haskell treats as impossible. Unlike
`only_error_is_outOfFuel` of `Proofs/Fuel.lean`, this does not assume that the
solver terminates. -/
theorem twoPhaseSimplex_error {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {err : SolverError}
    (h : twoPhaseSimplex fuel dm objs cs = .error err) : err = .outOfFuel := by
  obtain ⟨⟨tObjs, tCs, ts⟩, hpre⟩ :
      ∃ p, preprocess (collectAllVars objs cs) objs dm cs = p := ⟨_, rfl⟩
  obtain ⟨reserved, hres, -, hiff⟩ := exists_reserved_twoPhaseSimplex_iff hpre
  rcases (hiff fuel err).mp h with hfs | ⟨fs, hfs, hrs⟩
  · exact findFeasibleSolutionReserving_error hfs
  · obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_optimizeAllObjectives_eq_error hrs
    exact optimizeFeasibleSystem_error (findFeasibleSolutionReserving_some hfs)
      (fun v hv => Or.inl (hres tObj (List.of_mem_zip hpair).2 v hv)) hone

end Error

/-! ## Termination, given that `simplexPivot` stops -/

section Terminates

/-- Finitely many runs that each answer with their own fuel answer with one
common fuel, when more fuel keeps an answer: the largest of the fuels. -/
theorem exists_fuel_forall_mem {α : Type} {P : Nat → α → Prop}
    (hmono : ∀ {fuel fuel' : Nat} {a : α}, fuel ≤ fuel' → P fuel a → P fuel' a) (l : List α)
    (h : ∀ a ∈ l, ∃ fuel, P fuel a) : ∃ fuel, ∀ a ∈ l, P fuel a := by
  induction l with
  | nil => exact ⟨0, fun _ ha => nomatch ha⟩
  | cons a l ih =>
    obtain ⟨f₁, h₁⟩ := h a List.mem_cons_self
    obtain ⟨f₂, h₂⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max f₁ f₂, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono (Nat.le_max_left f₁ f₂) h₁
    · exact hmono (Nat.le_max_right f₁ f₂) (h₂ b hb)

/-- **Termination, reduced to one statement about `simplexPivot`.** If
`simplexPivot` answers, with some fuel, on every feasible dictionary that has
its objective row, then the solver answers every problem with some fuel. The
hypothesis is what Bland's rule gives: it is `simplexPivot_terminates` of
`Proofs/SimplexPivotTermination.lean`, and `solve_terminates` below is this
theorem applied to it. -/
theorem terminates_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Terminates solve := by
  intro dm objs cs
  obtain ⟨⟨tObjs, tCs, ts⟩, hpre⟩ :
      ∃ p, preprocess (collectAllVars objs cs) objs dm cs = p := ⟨_, rfl⟩
  obtain ⟨reserved, hres, hiff, -⟩ := exists_reserved_twoPhaseSimplex_iff hpre
  -- phase one answers with some fuel `fuel₁`
  obtain ⟨z, d, hf, hz, hok⟩ := exists_dict_findFeasibleSolutionReserving_ok reserved tCs
  obtain ⟨fuel₁, r, hr⟩ := hpivot z d hf hz
  obtain ⟨o, ho⟩ := hok fuel₁ ⟨r, hr⟩
  cases o with
  | none => exact ⟨fuel₁, _, solve_eq_some_iff.mpr ((hiff fuel₁ _).mpr (Or.inl ⟨ho, rfl⟩))⟩
  | some fs =>
    have hrep := findFeasibleSolutionReserving_some ho
    -- phase two answers for each objective pair with a fuel of its own
    have hall : ∀ pair ∈ objs.zip tObjs,
        ∃ fuel, ∃ o, optimizeFeasibleSystem fuel pair.2 fs = .ok o := by
      rintro ⟨obj, tObj⟩ hpair
      obtain ⟨z, d, hf, hz, hok⟩ := exists_dict_optimizeFeasibleSystem_ok hrep
        (fun v hv => Or.inl (hres tObj (List.of_mem_zip hpair).2 v hv))
      obtain ⟨fuel, r, hr⟩ := hpivot z d hf hz
      exact ⟨fuel, hok fuel ⟨r, hr⟩⟩
    -- and so for all of them with one fuel `fuel₂`
    obtain ⟨fuel₂, h₂⟩ := exists_fuel_forall_mem
      (P := fun fuel (pair : ObjectiveFunction × ObjectiveFunction) =>
        ∃ o, optimizeFeasibleSystem fuel pair.2 fs = .ok o)
      (fun hle ⟨o, ho⟩ => ⟨o, optimizeFeasibleSystem_eq_ok_of_le hle ho⟩) _ hall
    -- the larger of the two fuels serves both phases
    obtain ⟨rs, hrs⟩ := optimizeAllObjectives_eq_ok_of_forall (fuel := max fuel₁ fuel₂)
      (vars := collectAllVars objs cs) (ts := ts) fun pair hpair =>
        let ⟨o, ho⟩ := h₂ pair hpair
        ⟨o, optimizeFeasibleSystem_eq_ok_of_le (Nat.le_max_right fuel₁ fuel₂) ho⟩
    exact ⟨max fuel₁ fuel₂, _, solve_eq_some_iff.mpr ((hiff _ _).mpr (Or.inr ⟨fs, rs,
      findFeasibleSolutionReserving_eq_ok_of_le (Nat.le_max_left fuel₁ fuel₂) ho, hrs, rfl⟩))⟩

/-- **Total correctness, given that `simplexPivot` stops**: every answer is
true (`solve_sound`), every problem gets an answer with some fuel
(`terminates_of_simplexPivot`), and more fuel never changes an answer
(`solve_fuelMonotone`). Only the second uses the hypothesis. -/
theorem solve_correct_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Correct solve :=
  ⟨solve_sound, terminates_of_simplexPivot hpivot, solve_fuelMonotone⟩

end Terminates

/-! ## The solver terminates, and is correct

The hypothesis of the two theorems above is `simplexPivot_terminates`. -/

section Correct

/-- **The solver terminates**: for every problem there is an amount of fuel
with which `solve` answers. Not claimed: how much fuel that is. -/
theorem solve_terminates : Terminates solve :=
  terminates_of_simplexPivot simplexPivot_terminates

/-- **The solver is totally correct**, with no hypothesis: every answer is
true, every problem gets an answer with some fuel, and more fuel never changes
an answer. This is `Correct` of `SpecTermination.lean`. -/
theorem solve_correct : Correct solve :=
  solve_correct_of_simplexPivot simplexPivot_terminates

end Correct

end Linear.Simplex
