import Lean
import Linear

/-!
`#print axioms` for every theorem (and the one definition) of
`Linear/Simplex/Proofs/ExceptLemmas.lean` and `Linear/Simplex/Proofs/Fuel.lean`,
and for `mapAccumLM_eq_ok_of_forall`, the one lemma this branch adds to
`Linear/Simplex/Proofs/MapLemmas.lean`. The lists below are generated from the
`theorem`/`def` lines of the two new files. The command at the end is the
completeness check: it walks every declaration Lean recorded for the three
modules (auxiliary ones included, and all of `MapLemmas`, not only the new
lemma) and fails if any depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound`.

    nix develop -c lake env lean docs/process/proof-fuel/impl-check/Axioms.lean \
      > docs/process/proof-fuel/axioms.out 2>/dev/null

Lean writes its messages, errors included, to standard output; standard error
carries only the messages of `nix`.
-/

open Linear.Simplex


/-! ## `ExceptLemmas.lean` -/

#print axioms pure_eq
#print axioms throw_eq
#print axioms ok_bind
#print axioms error_bind
#print axioms bind_eq_ok
#print axioms bind_eq_error
#print axioms pure_eq_ok
#print axioms throw_ne_ok
#print axioms pure_ne_error
#print axioms throw_eq_error
#print axioms eq_ok_or_eq_error
#print axioms toOption_eq_some
#print axioms toOption_eq_none
#print axioms mapM_nil_eq_ok
#print axioms mapM_cons_eq_ok
#print axioms length_of_mapM_eq_ok
#print axioms getElem_of_mapM_eq_ok
#print axioms exists_of_mem_of_mapM_eq_ok
#print axioms map_of_mapM_eq_ok
#print axioms mapM_eq_ok_of_forall
#print axioms exists_of_mapM_eq_error
#print axioms foldlM_nil_eq_ok
#print axioms foldlM_cons_eq_ok
#print axioms foldlM_eq_ok_induction
#print axioms foldlM_eq_ok_of_forall

/-! ## `Fuel.lean` -/

#print axioms Refines
#print axioms Refines.refl
#print axioms Refines.bind
#print axioms mapM_refines
#print axioms Refines.eq_ok
#print axioms Refines.eq_impossible
#print axioms Refines.eq_outOfFuel
#print axioms Refines.trans
#print axioms simplexPivot_zero
#print axioms simplexPivot_succ
#print axioms simplexPivot_succ_of_missing
#print axioms simplexPivot_succ_of_optimal
#print axioms simplexPivot_succ_of_unbounded
#print axioms simplexPivot_succ_of_pivot
#print axioms simplexPivot_refines
#print axioms runPhaseOne_refines
#print axioms findFeasibleSolutionReserving_refines
#print axioms findFeasibleSolution_refines
#print axioms optimizeFeasibleSystem_refines
#print axioms optimizeOne_refines
#print axioms optimizeAllObjectives_refines
#print axioms twoPhaseSimplex_refines
#print axioms simplexPivot_eq_ok_of_le
#print axioms runPhaseOne_eq_ok_of_le
#print axioms findFeasibleSolutionReserving_eq_ok_of_le
#print axioms findFeasibleSolution_eq_ok_of_le
#print axioms optimizeFeasibleSystem_eq_ok_of_le
#print axioms optimizeOne_eq_ok_of_le
#print axioms optimizeAllObjectives_eq_ok_of_le
#print axioms twoPhaseSimplex_eq_ok_of_le
#print axioms impossible_persists
#print axioms solve_eq_some_iff
#print axioms solve_fuelMonotone
#print axioms twoPhaseSimplex_ok_unique
#print axioms only_error_is_outOfFuel

/-! ## `MapLemmas.lean`: the lemma added on this branch -/

#print axioms mapAccumLM_eq_ok_of_forall

/-! ## Completeness check -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := [`Linear.Simplex.Proofs.ExceptLemmas, `Linear.Simplex.Proofs.Fuel,
    `Linear.Simplex.Proofs.MapLemmas]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems := 0
  let mut others := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[idx.toNat]! do continue
    if info matches .thmInfo _ then theorems := theorems + 1 else others := others + 1
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do bad := bad.push (name, axioms)
  IO.println s!"checked {theorems} theorems and {others} other declarations of the three modules"
  if bad.isEmpty then
    IO.println "all depend on at most propext, Classical.choice, Quot.sound"
  else
    throwError "declarations with other axioms: {bad}"
