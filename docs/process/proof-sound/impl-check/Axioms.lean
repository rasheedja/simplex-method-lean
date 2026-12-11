import Lean
import Linear

/-!
`#print axioms` for every theorem this branch adds: the three new files
`Proofs/PhaseTwo.lean`, `Proofs/Sound.lean`, `Proofs/Termination.lean`, and
`foldr_induction` in `Proofs/LinearExpr.lean`. The branch adds no definition.
The lists for the new files are generated from their `theorem` lines (the
lines of the code blocks in the module docs left out). The command at the end
is the completeness check, as in
`docs/process/proof-transforms/impl-check/Axioms.lean`: it walks every
declaration Lean recorded for the three new modules and for `LinearExpr`
(auxiliary ones included) and fails if any depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound`. It also fails if one of the three
new modules holds a declaration that is neither a theorem nor something Lean
generated for a proof (the matchers of `let ⟨_, _⟩ := _` and `fun | _ => _`
inside proof terms, which it lists), which is the check that no definition was
added.

    nix develop -c lake env lean docs/process/proof-sound/impl-check/Axioms.lean \
      > docs/process/proof-sound/axioms.out 2>/dev/null

Lean writes its messages, errors included, to standard output; standard error
carries only the messages of `nix`.
-/

open Linear.Simplex

/-! ## The theorems the brief names -/

#print axioms solve_sound
#print axioms twoPhaseSimplex_error
#print axioms terminates_of_simplexPivot
#print axioms solve_correct_of_simplexPivot

/-! ## Added to `LinearExpr.lean` -/

#print axioms foldr_induction

/-! ## `PhaseTwo.lean` -/

#print axioms mem_signedObjective
#print axioms evalLinear_signedObjective
#print axioms value_phase2ObjectiveRow_substitute
#print axioms value_phase2ObjectiveRow
#print axioms value_phase2ObjectiveRow_of_sat
#print axioms coeff_phase2ObjectiveRow_eq_zero
#print axioms FeasibleSystem.Represents.objectiveVar_not_mem
#print axioms FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
#print axioms FeasibleSystem.Represents.holds_of_feasiblePoint_phase2
#print axioms FeasibleSystem.Represents.exists_feasiblePoint_phase2
#print axioms exists_displayResults_eq_optimal
#print axioms optimizeFeasibleSystem_eq_ok_unbounded
#print axioms optimizeFeasibleSystem_eq_ok_optimal
#print axioms optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok
#print axioms optimizeFeasibleSystem_eq_error
#print axioms optimizeFeasibleSystem_optimal
#print axioms optimizeFeasibleSystem_unbounded
#print axioms optimizeFeasibleSystem_error
#print axioms exists_dict_optimizeFeasibleSystem_ok
#print axioms optimizeOne_eq_ok
#print axioms exists_of_mem_of_optimizeAllObjectives_eq_ok
#print axioms map_objectiveFunction_of_optimizeAllObjectives_eq_ok
#print axioms optimizeAllObjectives_eq_ok_of_forall
#print axioms exists_of_optimizeAllObjectives_eq_error

/-! ## `Sound.lean` -/

#print axioms exists_reserved_twoPhaseSimplex_iff
#print axioms not_feasibleNonneg_of_findFeasibleSolutionReserving_eq_none
#print axioms FeasibleSystem.Represents.exists_feasibleNonneg
#print axioms isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok
#print axioms isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok
#print axioms twoPhaseSimplex_eq_ok_cases
#print axioms twoPhaseSimplex_infeasible
#print axioms twoPhaseSimplex_feasible
#print axioms twoPhaseSimplex_objectives
#print axioms exists_of_mem_objectiveResults
#print axioms twoPhaseSimplex_optimal_and_keys
#print axioms twoPhaseSimplex_optimal
#print axioms twoPhaseSimplex_keys
#print axioms twoPhaseSimplex_unbounded
#print axioms solve_sound

/-! ## `Termination.lean` -/

#print axioms twoPhaseSimplex_error
#print axioms exists_fuel_forall_mem
#print axioms terminates_of_simplexPivot
#print axioms solve_correct_of_simplexPivot

/-! ## Completeness check -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  -- label, module, and whether the whole module is new on this branch
  let groups : List (String × Name × Bool) :=
    [("PhaseTwo", `Linear.Simplex.Proofs.PhaseTwo, true),
     ("Sound", `Linear.Simplex.Proofs.Sound, true),
     ("Termination", `Linear.Simplex.Proofs.Termination, true),
     ("LinearExpr", `Linear.Simplex.Proofs.LinearExpr, false)]
  let mut bad : Array (Name × Array Name) := #[]
  let mut notTheorems : Array Name := #[]
  let mut generated : Array Name := #[]
  for (label, module, isNew) in groups do
    let mut theorems := 0
    let mut others := 0
    for (name, info) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[idx.toNat]! == module do continue
      if info matches .thmInfo _ then theorems := theorems + 1
      else
        others := others + 1
        if isNew then
          if name.isInternalDetail then generated := generated.push name
          else notTheorems := notTheorems.push name
      let axioms ← collectAxioms name
      unless axioms.all (allowed.contains ·) do bad := bad.push (name, axioms)
    IO.println s!"{label}: checked {theorems} theorems and {others} other declarations"
  unless notTheorems.isEmpty do
    throwError "declarations of the new modules that are not theorems: {notTheorems}"
  IO.println s!"the three new modules hold theorems only, and {generated.size} generated matchers:"
  for name in generated.qsort (·.toString < ·.toString) do IO.println s!"  {name}"
  if bad.isEmpty then
    IO.println "all depend on at most propext, Classical.choice, Quot.sound"
  else
    throwError "declarations with other axioms: {bad}"
