import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.Feasible

/-!
# Phase one: what it promises, and its two halves

`findFeasibleSolutionReserving fuel reserved cs` answers `none` ("infeasible"),
`some fs` ("feasible, and here is a dictionary to optimise over") or an error.
This file has the definitions the theorems about those answers are stated
with, and the cut of `runPhaseOne` into two halves that the proofs follow. The
proofs are in `Proofs/PhaseOneFinish.lean`, `Proofs/PhaseOneRows.lean`,
`Proofs/PhaseOneStart.lean` and `Proofs/PhaseOne.lean`.

## The definitions a reader has to trust

* `NonnegSolution cs y`: `y` is non-negative at every variable and satisfies
  every constraint of `cs`. "Infeasible" means there is none.
* `FeasibleSystem.Represents fs reserved cs`: what "feasible" comes with. The
  dictionary of `fs` is feasible, its slack, artificial and objective
  variables are none of the ids of `cs` or of `reserved`, the artificial
  variables are gone from it, and its feasible points are the solutions of
  `cs`: every solution extends to one (`extend`), and every one satisfies `cs`
  (`restrict`).

These two appear in the statements of the main theorems of
`Proofs/PhaseOne.lean` and in what phase two and the assembly build on them.

## The two halves, for the proofs only

`runPhaseOne` first builds a start state: a dictionary with no objective row,
the slack and artificial variables, and the id of the objective variable. That
half uses no fuel. It then inserts the phase-one objective row, runs
`simplexPivot`, reads the verdict and removes the artificial variables. The
value that passes between the two is a `FeasibleSystem`.

* `phaseOneStart` and `phaseOneFinish` are the text of `runPhaseOne` cut at
  its `if`, and `runPhaseOne_eq` proves that nothing was changed: it is by
  unfolding and `rfl`, so it stops compiling if the solver changes.
* `IsPhaseOneStart reserved cs start` is what the first half establishes and
  the second half assumes.

`phaseOneStart`, `phaseOneFinish`, `IsPhaseOneStart` and the helper
definitions of the other phase-one files are for the proofs of the phase-one
files only. No main theorem of `Proofs/PhaseOne.lean` mentions them, and a
later file should not either.

## Design decisions

* **Non-negative everywhere.** `NonnegSolution` asks `0 ≤ y v` at every
  variable, not only at the variables `cs` mentions. A solution that is
  non-negative at the mentioned variables becomes one by setting the others to
  0, which changes no constraint.
* **The correspondence is about the dictionary without its objective row.**
  With artificial variables the returned dictionary still holds the phase-one
  objective row under `fs.objectiveVar`; without them it has no such row.
  Phase two inserts its own row over it either way. So `extend` and `restrict`
  speak of `fs.dict.erase fs.objectiveVar`, and `Dict.sat_insert_iff` turns a
  solution of `fs.dict.insert fs.objectiveVar row` into one of it.
* **`restrict` gives the constraints, not a `NonnegSolution`.** A feasible
  point of a dictionary may be negative at the objective variable. The
  constraints do not mention it (`fresh`), so a caller can change it there.
* **Agreement off the fresh ids.** `extend` says `x v = y v` for every `v`
  that is not a slack variable, an artificial variable or the objective
  variable. With `fresh`, an objective over ids of `cs` and `reserved` has the
  same value at `x` and at `y`.
* **Coefficients for the objective variable, keys for the artificial ones.**
  `coeff_objective_eq_zero` says no row reads the objective variable, as a
  coefficient: after pivots only `Dict.WellFormed` is known, and that is about
  coefficients. `artificial_not_key` is the stronger key form, which the
  solver establishes by removing the keys.

## Contents

* `NonnegSolution`, `FeasibleSystem.Represents`, and
  `FeasibleSystem.Represents.exists_nonnegSolution`: a represented system has
  a solution.
* `phaseOneStart`, `phaseOneFinish`, `runPhaseOne_eq`.
* `IsPhaseOneStart`.

## Conventions

As in `Proofs/Feasible.lean`: no lemma is `@[simp]`, and an argument that a
hypothesis determines is implicit.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## What phase one promises -/

section Represents

/-- `y` is non-negative at every variable and satisfies every constraint: a
solution of the problem phase one is given. -/
def NonnegSolution (cs : List PolyConstraint) (y : Assignment) : Prop :=
  (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y

/-- What phase one promises about the `FeasibleSystem` it returns for the
constraints `cs` and the reserved ids `reserved`. -/
structure FeasibleSystem.Represents (fs : FeasibleSystem) (reserved : TreeSet Var)
    (cs : List PolyConstraint) : Prop where
  /-- `simplexPivot` may be started on the dictionary once an objective row is
  inserted. -/
  feasible : Dict.Feasible fs.objectiveVar fs.dict
  /-- No row reads the objective variable. With `feasible` this is what
  `Dict.Feasible.insert_objective` asks of the old rows. -/
  coeff_objective_eq_zero : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    coeff row.varMapSum fs.objectiveVar = 0
  /-- No id of `cs` or of `reserved` is a slack variable, an artificial
  variable or the objective variable. An objective whose keys are ids of `cs`
  or of `reserved` therefore mentions none of them. -/
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar
  /-- No artificial variable is basic. -/
  artificial_not_mem : ∀ a ∈ fs.artificialVars, a ∉ fs.dict
  /-- No artificial variable is a key of a row. -/
  artificial_not_key : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    ∀ a ∈ fs.artificialVars, a ∉ row.varMapSum
  /-- Every solution of the problem is, on the ids that are not fresh, a
  feasible point of the dictionary without its objective row. -/
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
      ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v
  /-- Every feasible point of the dictionary without its objective row
  satisfies the constraints. -/
  restrict : ∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
    ∀ c ∈ cs, c.Holds x

/-- A represented system has a solution: the basic solution of the dictionary
without its objective row, which is 0 at the objective variable. This is what
`Sound.feasible` asks of the answer "feasible". -/
theorem FeasibleSystem.Represents.exists_nonnegSolution {fs : FeasibleSystem}
    {reserved : TreeSet Var} {cs : List PolyConstraint} (h : fs.Represents reserved cs) :
    ∃ y, NonnegSolution cs y := by
  have hp := (h.feasible.erase fs.objectiveVar).feasiblePoint_extend_zero
  refine ⟨_, fun v => ?_, h.restrict _ hp⟩
  by_cases hv : v = fs.objectiveVar
  · rw [hv, Dict.extend_zero_of_not_mem _ (not_mem_of_getElem?_eq_none TreeMap.getElem?_erase_self)]
    exact Rat.le_refl
  · exact hp.nonneg hv

end Represents

/-! ## `runPhaseOne` in two halves

The two functions below are the body of `runPhaseOne`
(`Solver/TwoPhase.lean`), cut where it tests whether there are artificial
variables. They are definitions of this proof file, not edits to the solver,
and they are never run. -/

section Halves

/-- Everything `runPhaseOne` computes before it looks at the artificial
variables: the start dictionary without an objective row, the slack and
artificial variables, and the id of the objective variable. -/
def phaseOneStart (reservedVars : TreeSet Var) (unsimplifiedSystem : List PolyConstraint) :
    Except SolverError FeasibleSystem := do
  let system := simplifySystem unsimplifiedSystem
  let variableConstraints := system.filter (fun constraint => !isConstantConstraint constraint)
  let maxVar := (reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0
  let (systemWithSlackVars, slackVars) :=
    runPhaseOne.systemInStandardForm variableConstraints maxVar
  let maxVarWithSlackVars := slackVars.max?.getD maxVar
  let (systemWithBasicVars, artificialVars) ←
    runPhaseOne.systemWithArtificialVars systemWithSlackVars maxVarWithSlackVars
  let finalMaxVar := artificialVars.max?.getD maxVarWithSlackVars
  pure
    { dict := tableauInDictionaryForm systemWithBasicVars
      slackVars := slackVars
      artificialVars := artificialVars
      objectiveVar := finalMaxVar + 1 }

/-- The rest of `runPhaseOne`, from the start state: with no artificial
variables the start state is the answer; otherwise insert the phase-one
objective row, run `simplexPivot`, read the verdict off the objective row and
remove the artificial variables. -/
def phaseOneFinish (fuel : Nat) (start : FeasibleSystem) :
    Except SolverError (Option FeasibleSystem) :=
  if start.artificialVars.isEmpty then pure (some start)
  else do
    let artificialVarSet := Std.TreeSet.ofList start.artificialVars
    let phase1System :=
      start.dict.insert start.objectiveVar
        (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
    let mPhase1Dict ← simplexPivot fuel start.objectiveVar phase1System
    match mPhase1Dict with
    | some phase1Dict =>
      let eliminateArtificialVarsFromPhase1Tableau :=
        phase1Dict.map
          (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet })
      match eliminateArtificialVarsFromPhase1Tableau[start.objectiveVar]? with
      | none => throw (.impossible "findFeasibleSolution: objective row missing after phase one")
      | some row =>
        if row.constant = 0 then
          let dict ←
            runPhaseOne.removeArtificialBasics start.artificialVars artificialVarSet phase1Dict
          pure
            (some
              { dict := dict
                slackVars := start.slackVars
                artificialVars := start.artificialVars
                objectiveVar := start.objectiveVar })
        else if row.constant < 0 then
          pure none
        else
          throw
            (.impossible
              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")
    | none =>
      -- The phase-one objective is minus a sum of non-negative artificial
      -- variables, so it is at most zero and cannot be unbounded.
      throw
        (.impossible
          "findFeasibleSolution: Objective is unbounded in phase one. This should be impossible. System that could not be pivoted (in Dict form)")

/-- `runPhaseOne` is its two halves. The proof unfolds both sides and closes
each case by `rfl`: the kernel has checked that `phaseOneStart` followed by
`phaseOneFinish` is the solver's text. -/
theorem runPhaseOne_eq (fuel : Nat) (reservedVars : TreeSet Var)
    (unsimplifiedSystem : List PolyConstraint) :
    runPhaseOne fuel reservedVars unsimplifiedSystem
      = phaseOneStart reservedVars unsimplifiedSystem >>= phaseOneFinish fuel := by
  unfold runPhaseOne phaseOneStart
  dsimp only
  cases runPhaseOne.systemWithArtificialVars _ _ with
  | error e => rfl
  | ok p =>
    obtain ⟨systemWithBasicVars, artificialVars⟩ := p
    rfl

end Halves

/-! ## The interface between the two halves

`IsPhaseOneStart` differs from `FeasibleSystem.Represents` in two ways. The
artificial variables are still there: they are basic (`artificial_mem`), a
point must have them at 0 for `restrict`, and `extend` gives such a point. And
the dictionary has no objective row (`objective_not_mem`), so `extend` and
`restrict` speak of it as it is, not with that row erased. -/

section Interface

/-- What the first half of `runPhaseOne` establishes about its start state,
and all the second half assumes. -/
structure IsPhaseOneStart (reserved : TreeSet Var) (cs : List PolyConstraint)
    (start : FeasibleSystem) : Prop where
  /-- The start dictionary is well formed and its constants are
  non-negative. -/
  feasible : Dict.Feasible start.objectiveVar start.dict
  /-- The start dictionary has no objective row yet. -/
  objective_not_mem : start.objectiveVar ∉ start.dict
  /-- No row reads the objective variable. -/
  coeff_objective_eq_zero : ∀ (v : Var) (row : DictValue), start.dict[v]? = some row →
    coeff row.varMapSum start.objectiveVar = 0
  /-- Every artificial variable is basic. -/
  artificial_mem : ∀ a ∈ start.artificialVars, a ∈ start.dict
  /-- No id of `cs` or of `reserved` is a slack variable, an artificial
  variable or the objective variable. -/
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ start.slackVars ∧ v ∉ start.artificialVars ∧ v ≠ start.objectiveVar
  /-- Every solution of the problem is, on the ids that are not fresh, a
  solution of the start dictionary that is non-negative off the objective
  variable and 0 at the artificial variables. -/
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, start.dict.Sat x ∧ (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) ∧
      (∀ a ∈ start.artificialVars, x a = 0) ∧
      ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar → x v = y v
  /-- Every such solution of the start dictionary satisfies the constraints. -/
  restrict : ∀ x, start.dict.Sat x → (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) →
    (∀ a ∈ start.artificialVars, x a = 0) → ∀ c ∈ cs, c.Holds x

/-- The objective variable is not an artificial variable: it has no row, and
every artificial variable has one. -/
theorem IsPhaseOneStart.objective_not_artificial {reserved : TreeSet Var}
    {cs : List PolyConstraint} {start : FeasibleSystem} (h : IsPhaseOneStart reserved cs start) :
    start.objectiveVar ∉ start.artificialVars :=
  fun ha => h.objective_not_mem (h.artificial_mem _ ha)

end Interface

end Linear.Simplex
