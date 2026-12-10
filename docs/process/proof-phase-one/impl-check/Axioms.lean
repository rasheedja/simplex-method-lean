import Lean
import Linear

/-!
`#print axioms` for every definition and theorem of the five phase-one files
(`PhaseOneDefs`, `PhaseOneFinish`, `PhaseOneRows`, `PhaseOneStart`, `PhaseOne`
in `Linear/Simplex/Proofs/`) and for the fourteen lemmas this branch added to
`Dict.lean`, `Feasible.lean`, `ExceptLemmas.lean` and `MapLemmas.lean`. The
lists for the five files are generated from their
`theorem`/`def`/`abbrev`/`structure` lines after the module doc. The command at the end is the
completeness check: it walks every declaration Lean recorded for the modules
(auxiliary ones included) and fails if any depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound`. It walks the five new modules,
and then the four library modules this branch edited.

    nix develop -c lake env lean docs/process/proof-phase-one/impl-check/Axioms.lean \
      > docs/process/proof-phase-one/axioms.out 2>/dev/null

Lean writes its messages, errors included, to standard output; standard error
carries only the messages of `nix`.
-/

open Linear.Simplex

/-! ## Part 0: the additions to the library files -/

#print axioms DictValue.value_update_of_coeff_eq_zero
#print axioms Dict.getElem?_erase_eq_some_iff
#print axioms Dict.getElem?_insert_eq_some_iff
#print axioms Dict.sat_erase_iff
#print axioms Dict.sat_insert_iff
#print axioms Dict.Sat.erase
#print axioms Dict.sat_erase_of_not_mem
#print axioms Dict.WellFormed.erase
#print axioms Dict.WellFormed.insert
#print axioms Dict.sat_insert_update
#print axioms Dict.Feasible.erase
#print axioms Dict.Feasible.insert_objective
#print axioms foldlM_eq_ok_of_forall_mem
#print axioms mem_ofList_iff

/-! ## `PhaseOneDefs.lean` -/

#print axioms NonnegSolution
#print axioms FeasibleSystem.Represents
#print axioms FeasibleSystem.Represents.exists_nonnegSolution
#print axioms phaseOneStart
#print axioms phaseOneFinish
#print axioms runPhaseOne_eq
#print axioms IsPhaseOneStart

/-! ## `PhaseOneFinish.lean` -/

#print axioms DictValue.value_withoutKeys_of_assignment_eq_zero
#print axioms DictValue.value_withoutKeys
#print axioms stripRows
#print axioms getElem?_stripRows
#print axioms getElem?_stripRows_eq_some_iff
#print axioms mem_stripRows
#print axioms Dict.WellFormed.stripRows
#print axioms Dict.Feasible.stripRows
#print axioms sat_stripRows_iff
#print axioms exists_sat_of_sat_erase_stripRows
#print axioms mem_toList_restrictKeys_ofList
#print axioms value_createArtificialObjectiveRow
#print axioms coeff_createArtificialObjectiveRow_eq_zero
#print axioms phase1System
#print axioms IsPhaseOneStart.artRow_coeff_objective
#print axioms IsPhaseOneStart.feasible_phase1System
#print axioms IsPhaseOneStart.sat_phase1System_iff
#print axioms IsPhaseOneStart.objective_eq
#print axioms IsPhaseOneStart.sum_nonneg
#print axioms IsPhaseOneStart.objective_nonpos
#print axioms IsPhaseOneStart.artificial_eq_zero
#print axioms IsPhaseOneStart.objective_eq_zero
#print axioms IsPhaseOneStart.exists_feasiblePoint
#print axioms removeBasic_select_some
#print axioms removeBasic_select_none
#print axioms value_eq_zero_of_removeBasic_select_none
#print axioms RemoveInv
#print axioms removeBasic_step
#print axioms foldlM_removeBasic
#print axioms IsPhaseOneStart.verdict
#print axioms IsPhaseOneStart.not_unbounded
#print axioms IsPhaseOneStart.represents_of_isEmpty
#print axioms IsPhaseOneStart.represents_of_removeInv
#print axioms removeArtificialBasics_eq
#print axioms phaseOneFinish_of_isEmpty
#print axioms phaseOneFinish_of_error
#print axioms phaseOneFinish_of_none
#print axioms phaseOneFinish_of_some
#print axioms phaseOneFinish_cases
#print axioms phaseOneFinish_eq_some
#print axioms phaseOneFinish_some
#print axioms phaseOneFinish_objective_mem_iff
#print axioms phaseOneFinish_none
#print axioms phaseOneFinish_error

/-! ## `PhaseOneRows.lean` -/

#print axioms IsStd
#print axioms toStandardEquation_cases
#print axioms toStandardEquation_state
#print axioms IsStd.shape
#print axioms IsStd.holds_of_holds
#print axioms evalLinear_insert_slack
#print axioms toStandardEquation_holds
#print axioms WellShaped
#print axioms IsStd.wellShaped
#print axioms WellShaped.holds_iff
#print axioms artCoeff
#print axioms artCoeff_ne_zero
#print axioms div_artCoeff_nonneg
#print axioms toTableauRow_cases
#print axioms IsRow
#print axioms IsRow.facts
#print axioms dictRow
#print axioms getElem?_tableauInDictionaryForm
#print axioms value_dictRow
#print axioms value_dictRow_iff
#print axioms coeff_dictRow_eq_zero

/-! ## `PhaseOneStart.lean` -/

#print axioms SlackCompat
#print axioms stdForm_facts
#print axioms stdForm_extend
#print axioms RowCompat
#print axioms RowCompat.symm
#print axioms tableauRows_ok
#print axioms tableauRows_facts
#print axioms tableauRows_pairwise
#print axioms pairwise_forall_mem
#print axioms tableauOf
#print axioms getElem?_tableauOf
#print axioms getElem?_tableauInDictionaryForm_tableauOf
#print axioms exists_of_mem_tableauInDictionaryForm_tableauOf
#print axioms le_maxVar
#print axioms max?_getD_bounds
#print axioms systemInStandardForm_eq
#print axioms systemWithArtificialVars_eq_ok
#print axioms phaseOneStart_eq_ok
#print axioms phaseOneStart_ok
#print axioms phaseOneStart_spec

/-! ## `PhaseOne.lean` -/

#print axioms exists_isPhaseOneStart_runPhaseOne_eq
#print axioms runPhaseOne_some
#print axioms runPhaseOne_none
#print axioms runPhaseOne_error
#print axioms findFeasibleSolutionReserving_eq_of_nil
#print axioms findFeasibleSolutionReserving_eq_of_ne_nil
#print axioms findFeasibleSolutionReserving_none
#print axioms findFeasibleSolutionReserving_some
#print axioms findFeasibleSolutionReserving_objective_mem_iff
#print axioms findFeasibleSolutionReserving_error
#print axioms exists_feasible_mem
#print axioms exists_dict_findFeasibleSolutionReserving_ok
#print axioms findFeasibleSolution_none
#print axioms findFeasibleSolution_some
#print axioms findFeasibleSolution_objective_mem_iff
#print axioms findFeasibleSolution_error

/-! ## Completeness -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let groups : List (String × List Name) :=
    [("The five phase-one files",
      [`Linear.Simplex.Proofs.PhaseOneDefs, `Linear.Simplex.Proofs.PhaseOneFinish,
       `Linear.Simplex.Proofs.PhaseOneRows, `Linear.Simplex.Proofs.PhaseOneStart,
       `Linear.Simplex.Proofs.PhaseOne]),
     ("Dict, Feasible, ExceptLemmas and MapLemmas",
      [`Linear.Simplex.Proofs.Dict, `Linear.Simplex.Proofs.Feasible,
       `Linear.Simplex.Proofs.ExceptLemmas, `Linear.Simplex.Proofs.MapLemmas])]
  let mut bad : Array (Name × Array Name) := #[]
  for (label, modules) in groups do
    let mut theorems := 0
    let mut others := 0
    for (name, info) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      unless modules.contains env.header.moduleNames[idx.toNat]! do continue
      if info matches .thmInfo _ then theorems := theorems + 1 else others := others + 1
      let axioms ← collectAxioms name
      unless axioms.all (allowed.contains ·) do bad := bad.push (name, axioms)
    IO.println s!"{label}: checked {theorems} theorems and {others} other declarations"
  if bad.isEmpty then
    IO.println "all depend on at most propext, Classical.choice, Quot.sound"
  else
    throwError "declarations with other axioms: {bad}"
