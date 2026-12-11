import Linear.Simplex.Proofs.PhaseOne
import Linear.Simplex.Proofs.PhaseTwo
import Linear.Simplex.Proofs.Preprocess

/-!
# The solver is sound

```
theorem solve_sound (fuel : Nat) : Sound (solve fuel)
```

`Sound` is the specification of `Spec.lean`, and `solve fuel` is the solver of
`Solver/TwoPhase.lean` run with the fuel `fuel`, which bounds the pivots of
each run of the pivoting loop (`n` pivots need fuel `n + 1`). The theorem has
no hypothesis: it holds for every amount of fuel, every domain map, every list
of objectives and every list of constraints.

The statement is written with `Spec.lean`, `Types.lean` and the solver only.
No definition of a proof file occurs in it, so a reader who agrees with
`Spec.lean` needs to trust nothing else that this development defines.

## What is proved

Whenever `solve fuel` gives an answer, the answer is true:

* "infeasible" means that the problem has no feasible point;
* "feasible" means that it has one, and comes with one result per objective,
  in the order of the objectives;
* "optimal" comes with a point that is feasible and that no feasible point
  beats, and the reported map assigns values only to variables the problem
  mentions;
* "unbounded" means that feasible points reach arbitrarily good values of the
  objective.

These are the six fields of `Sound`.

## What is not proved

**That an answer is given.** `solve fuel` returns `none` when the fuel runs
out, and `Sound` allows `none` always: a solver that never answers is sound.
So this file says nothing about termination. With too little fuel the solver
gives no answer, and the theorem is still true of it: with fuel 0, for
example, it answers only the problems that need no run of the pivoting loop,
and `solve_sound 0` says only that those few answers are true. What is known about
answers being given is in `Proofs/Termination.lean`: the solver never reaches
an "impossible" state, and it answers every problem with some fuel
(`solve_terminates`), because `simplexPivot` stops
(`Proofs/SimplexPivotTermination.lean`).

Also not claimed, because `Sound` does not claim it: which optimal point is
reported when there are several, and anything about the contents of
`result.feasibleSystem` beyond `none`/`some`. `Sound` does not mention
`result.transforms` and `result.originalVars` either.
`Proofs/FurtherObjective.lean` says what those two are, and proves what they
are for.

## The theorems for `twoPhaseSimplex`

`solve fuel` is `twoPhaseSimplex fuel` with an error read as "no answer"
(`solve_eq_some_iff`). Each field of `Sound` is a theorem about
`twoPhaseSimplex`, with the hypotheses of the field in the same order:

```
theorem twoPhaseSimplex_infeasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hnone : result.feasibleSystem = none) (x : Assignment) : ¬ Feasible dm objs cs x

theorem twoPhaseSimplex_feasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) : ∃ x, Feasible dm objs cs x

theorem twoPhaseSimplex_objectives (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) :
    result.objectiveResults.map (·.objectiveFunction) = objs

theorem twoPhaseSimplex_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m)

theorem twoPhaseSimplex_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) : ∀ var ∈ m, Mentions objs cs var

theorem twoPhaseSimplex_unbounded (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) (hu : r.outcome = .unbounded) :
    IsUnbounded dm objs cs r.objectiveFunction
```

## How the proof is organised

`twoPhaseSimplex` is four steps: `preprocess` rewrites the problem into one
over non-negative variables; phase one (`findFeasibleSolutionReserving`)
decides whether the rewritten constraints have a solution and returns a
dictionary; phase two (`optimizeFeasibleSystem`) optimises each rewritten
objective over that dictionary; `postprocess` carries each reported point back
to the caller's variables. Each step has its theorems in an earlier file. This
file puts them together and proves nothing about the mathematics of any step.

1. **`twoPhaseSimplex`, taken apart**
   (`exists_reserved_twoPhaseSimplex_iff`): a run answers exactly when phase
   one says "infeasible", or phase one returns a feasible system and every
   objective is optimised over it; and a run fails exactly when one of the two
   fails. This is the only place outside `Proofs/Fuel.lean` where
   `twoPhaseSimplex` is unfolded.
2. **The phases, in the terms of the transformed problem.** The theorems of
   the phases speak of solutions that are non-negative at every variable
   (`NonnegSolution`). The theorems about `preprocess` and `postprocess` speak
   of `FeasibleNonneg`, `IsOptimalNonneg` and `IsUnboundedNonneg`, which ask
   for non-negativity at the mentioned variables only. Four short lemmas
   restate the phase theorems in the second form, each with one bridge lemma
   of `Proofs/Nonneg.lean`.
3. **The fields.** `twoPhaseSimplex_eq_ok_cases` names the results of
   `preprocess` and says what phase one's answer means;
   `exists_of_mem_objectiveResults` traces one objective result back to its
   objective and the outcome of phase two for it. Each field is then one
   transport theorem of `Proofs/Preprocess.lean` applied to one lemma of 2.

The set of reserved ids that `twoPhaseSimplex` hands to phase one appears as
"some set that holds every key of every transformed objective". The proofs of
this file do not use that: the answers of phase two are true for every
objective. `Proofs/Termination.lean` uses it, and it needs the set to be fixed
by the problem, before the fuel is chosen.

A problem with no objective, and a problem with several, need no case of their
own: the list of objective results is the `mapM` of phase two over the
objectives, and what phase one established about the feasible system serves
every run of phase two.

## Conventions

As in `Proofs/PhaseOne.lean`: no lemma here is `@[simp]`, and an argument that
a hypothesis determines is implicit. This file adds no definition.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## `twoPhaseSimplex`, taken apart -/

section TakenApart

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

/-- **`twoPhaseSimplex`, taken apart.** With the three results of `preprocess`
named, a run answers in exactly two ways: phase one says "infeasible", or
phase one gives a feasible system and every objective pair is optimised over
it. Either way the result holds the transforms and the variables of the
problem. A run fails exactly when phase one fails or the optimisation of the
objective pairs does. The set of reserved ids is fixed by the problem before
the fuel is chosen, and it holds every key of every transformed objective.
This is the only place outside `Proofs/Fuel.lean` where `twoPhaseSimplex` is
unfolded. -/
theorem exists_reserved_twoPhaseSimplex_iff
    (hpre : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    ∃ reserved : TreeSet Var, (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      (∀ (fuel : Nat) (result : SimplexResult),
        twoPhaseSimplex fuel dm objs cs = .ok result ↔
          (findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
            result =
              { feasibleSystem := none
                objectiveResults := []
                transforms := ts
                originalVars := collectAllVars objs cs }) ∨
          ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
            optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
            result =
              { feasibleSystem := some fs
                objectiveResults := rs
                transforms := ts
                originalVars := collectAllVars objs cs }) ∧
      ∀ (fuel : Nat) (err : SolverError),
        twoPhaseSimplex fuel dm objs cs = .error err ↔
          findFeasibleSolutionReserving fuel reserved tCs = .error err ∨
          ∃ fs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
            optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs)
              = .error err := by
  -- the reserved set, written as the solver writes it: the keys of the transformed
  -- objectives and the fixed variables
  refine ⟨unions (tObjs.map (fun obj => keysSet obj.objective)) ∪
      TreeSet.ofList (ts.filterMap (fun
        | .fix fixedVar _ => some fixedVar
        | _ => none)), fun o ho v hv => ?_, fun fuel result => ?_, fun fuel err => ?_⟩
  · rw [TreeSet.mem_union_iff]
    exact Or.inl ((mem_unions_map _ _ v).mpr ⟨o, ho, (mem_keysSet _ v).mpr hv⟩)
  · unfold twoPhaseSimplex
    dsimp only
    rw [hpre]
    dsimp only
    constructor
    · intro h
      obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
      cases mfs with
      | none => exact Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩
      | some fs =>
        obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
        exact Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩
    · rintro (⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩)
      · exact bind_eq_ok.mpr ⟨none, hfs, rfl⟩
      · exact bind_eq_ok.mpr ⟨some fs, hfs, bind_eq_ok.mpr ⟨rs, hrs, rfl⟩⟩
  · unfold twoPhaseSimplex
    dsimp only
    rw [hpre]
    dsimp only
    constructor
    · intro h
      rcases bind_eq_error.mp h with hfs | ⟨mfs, hfs, hrest⟩
      · exact Or.inl hfs
      · cases mfs with
        | none => cases hrest
        | some fs =>
          rcases bind_eq_error.mp hrest with hrs | ⟨rs, -, hres⟩
          · exact Or.inr ⟨fs, hfs, hrs⟩
          · cases hres
    · rintro (hfs | ⟨fs, hfs, hrs⟩)
      · exact bind_eq_error.mpr (Or.inl hfs)
      · exact bind_eq_error.mpr (Or.inr ⟨some fs, hfs, bind_eq_error.mpr (Or.inl hrs)⟩)

end TakenApart

/-! ## The phases, in the terms of the transformed problem

The phases speak of solutions that are non-negative at every variable. The
transport theorems of `Proofs/Preprocess.lean` ask for `FeasibleNonneg`,
`IsOptimalNonneg` and `IsUnboundedNonneg`, which also know the list of
objectives. The bridge lemmas of `Proofs/Nonneg.lean` go between the two. -/

section Phases

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint} {fs : FeasibleSystem}
  {objs : List ObjectiveFunction} {obj : ObjectiveFunction}

/-- Phase one's "infeasible": the transformed problem has no feasible point,
whatever the objectives. -/
theorem not_feasibleNonneg_of_findFeasibleSolutionReserving_eq_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (objs : List ObjectiveFunction)
    (y : Assignment) : ¬ FeasibleNonneg objs cs y := fun hy =>
  let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
  findFeasibleSolutionReserving_none h y' ⟨h0, hcs⟩

/-- Phase one's "feasible": the transformed problem has a feasible point,
whatever the objectives. -/
theorem FeasibleSystem.Represents.exists_feasibleNonneg (h : fs.Represents reserved cs)
    (objs : List ObjectiveFunction) : ∃ y, FeasibleNonneg objs cs y :=
  let ⟨y, h0, hcs⟩ := h.exists_nonnegSolution
  ⟨y, feasibleNonneg_of_nonneg hcs h0⟩

/-- Phase two's "optimal": the reported point is optimal for the transformed
problem, whatever the other objectives. -/
theorem isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hobj : obj ∈ objs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    IsOptimalNonneg objs cs obj (assignmentOf m) := by
  obtain ⟨⟨h0, hcs⟩, hbest⟩ := optimizeFeasibleSystem_optimal h hrun
  exact isOptimalNonneg_of_forall_nonneg hobj (feasibleNonneg_of_nonneg hcs h0)
    fun y' h0' hcs' => hbest y' ⟨h0', hcs'⟩

/-- Phase two's "unbounded": the transformed problem is unbounded for the
objective, whatever the other objectives. -/
theorem isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (objs : List ObjectiveFunction) :
    IsUnboundedNonneg objs cs obj :=
  isUnboundedNonneg_of_forall_exists_nonneg fun bound =>
    let ⟨y, ⟨h0, hcs⟩, hbeat⟩ := optimizeFeasibleSystem_unbounded h hrun bound
    ⟨y, h0, hcs, hbeat⟩

end Phases

/-! ## The fields of `Sound`, for `twoPhaseSimplex`

Two lemmas say what a run that answers consists of. The six theorems named
after the fields of `Sound` follow, each from one transport theorem of
`Proofs/Preprocess.lean`. -/

section Fields

variable {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
  {cs : List PolyConstraint} {result : SimplexResult}

/-- **A run that answers**, with what phase one says about its answer: either
"infeasible", or a feasible system that represents the transformed
constraints, and the results of optimising every objective pair over it. In
both cases the result holds the transforms and the variables of the problem. -/
theorem twoPhaseSimplex_eq_ok_cases (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
          result =
            { feasibleSystem := none
              objectiveResults := []
              transforms := ts
              originalVars := collectAllVars objs cs }) ∨
        ∃ fs rs, fs.Represents reserved tCs ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result =
            { feasibleSystem := some fs
              objectiveResults := rs
              transforms := ts
              originalVars := collectAllVars objs cs }) := by
  obtain ⟨⟨tObjs, tCs, ts⟩, hpre⟩ :
      ∃ p, preprocess (collectAllVars objs cs) objs dm cs = p := ⟨_, rfl⟩
  obtain ⟨reserved, hres, hiff, -⟩ := exists_reserved_twoPhaseSimplex_iff hpre
  refine ⟨tObjs, tCs, ts, reserved, hpre, hres, ?_⟩
  rcases (hiff fuel result).mp h with hnone | ⟨fs, rs, hfs, hrs, hresult⟩
  · exact Or.inl hnone
  · exact Or.inr ⟨fs, rs, findFeasibleSolutionReserving_some hfs, hrs, hresult⟩

/-- **`Sound.infeasible`**: when the solver says "infeasible", the problem has
no feasible point. -/
theorem twoPhaseSimplex_infeasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hnone : result.feasibleSystem = none) (x : Assignment) : ¬ Feasible dm objs cs x := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨hfs, -⟩ | ⟨fs, rs, -, -, rfl⟩
  · exact not_feasible_of_preprocess hpre
      (not_feasibleNonneg_of_findFeasibleSolutionReserving_eq_none hfs tObjs) x
  · cases hnone

/-- **`Sound.feasible`**: when the solver says "feasible", the problem has a
feasible point. -/
theorem twoPhaseSimplex_feasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) : ∃ x, Feasible dm objs cs x := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs, rs, hrep, -, -⟩
  · cases hsome
  · obtain ⟨y, hy⟩ := hrep.exists_feasibleNonneg tObjs
    exact ⟨_, feasible_decode hpre hy⟩

/-- **`Sound.objectives`**: a feasible answer has one result per objective, in
the order of the objectives. -/
theorem twoPhaseSimplex_objectives (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) :
    result.objectiveResults.map (·.objectiveFunction) = objs := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs, rs, -, hrs, rfl⟩
  · cases hsome
  · rw [map_objectiveFunction_of_optimizeAllObjectives_eq_ok hrs]
    exact List.map_fst_zip (Nat.le_of_eq (length_of_preprocess hpre).symm)

/-- **One objective result**, traced back to its objective pair and the
outcome of phase two for it: the original objective is paired with a
transformed objective `tObj`, phase two answered `outcome` for `tObj` over a
feasible system that represents the transformed constraints, and the result
holds `outcome`, postprocessed. -/
theorem exists_of_mem_objectiveResults (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) :
    ∃ tObjs tCs ts reserved fs tObj outcome,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      fs.Represents reserved tCs ∧
      (r.objectiveFunction, tObj) ∈ objs.zip tObjs ∧
      optimizeFeasibleSystem fuel tObj fs = .ok outcome ∧
      r.outcome = postprocess (collectAllVars objs cs) ts outcome := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs, rs, hrep, hrs, rfl⟩
  · cases hr
  · obtain ⟨⟨obj, tObj⟩, hpair, outcome, hout, rfl⟩ :=
      exists_of_mem_of_optimizeAllObjectives_eq_ok hrs hr
    exact ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, hres, hrep, hpair, hout, rfl⟩

/-- `Sound.optimal` and `Sound.keys` together: `postprocess_eq_optimal` gives
both at once. The two theorems below are its two halves. -/
theorem twoPhaseSimplex_optimal_and_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) ∧
      ∀ var ∈ m, Mentions objs cs var := by
  obtain ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, -, hrep, hpair, hout, hpost⟩ :=
    exists_of_mem_objectiveResults h hr
  rw [hm] at hpost
  cases outcome with
  | unbounded => cases hpost
  | optimal m₀ =>
    exact postprocess_eq_optimal hpre hpair
      (isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok hrep (List.of_mem_zip hpair).2 hout)
      hpost.symm

/-- **`Sound.optimal`**: when the solver says "optimal", the reported point is
feasible and no feasible point is better for the objective. -/
theorem twoPhaseSimplex_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) :=
  (twoPhaseSimplex_optimal_and_keys h hr hm).1

/-- **`Sound.keys`**: an optimal answer assigns values only to variables the
problem mentions. -/
theorem twoPhaseSimplex_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) : ∀ var ∈ m, Mentions objs cs var :=
  (twoPhaseSimplex_optimal_and_keys h hr hm).2

/-- **`Sound.unbounded`**: when the solver says "unbounded", feasible points
reach arbitrarily good values of the objective. -/
theorem twoPhaseSimplex_unbounded (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) (hu : r.outcome = .unbounded) :
    IsUnbounded dm objs cs r.objectiveFunction := by
  obtain ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, -, hrep, hpair, hout, hpost⟩ :=
    exists_of_mem_objectiveResults h hr
  rw [hu] at hpost
  cases outcome with
  | optimal m₀ => cases hpost
  | unbounded =>
    exact isUnbounded_of_preprocess hpre hpair
      (isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok hrep hout tObjs)

end Fields

/-! ## The theorem -/

/-- **The solver is sound.** With any amount of fuel, every answer of `solve`
is true. Not claimed: that `solve fuel` answers; `Sound` allows "no answer"
always, and with too little fuel that is what the solver gives. -/
theorem solve_sound (fuel : Nat) : Sound (solve fuel) where
  infeasible := fun _ _ _ _ hs hnone =>
    twoPhaseSimplex_infeasible (solve_eq_some_iff.mp hs) hnone
  feasible := fun _ _ _ _ hs hsome => twoPhaseSimplex_feasible (solve_eq_some_iff.mp hs) hsome
  objectives := fun _ _ _ _ hs hsome => twoPhaseSimplex_objectives (solve_eq_some_iff.mp hs) hsome
  optimal := fun _ _ _ _ hs _ hr _ hm => twoPhaseSimplex_optimal (solve_eq_some_iff.mp hs) hr hm
  keys := fun _ _ _ _ hs _ hr _ hm => twoPhaseSimplex_keys (solve_eq_some_iff.mp hs) hr hm
  unbounded := fun _ _ _ _ hs _ hr hu => twoPhaseSimplex_unbounded (solve_eq_some_iff.mp hs) hr hu

end Linear.Simplex
