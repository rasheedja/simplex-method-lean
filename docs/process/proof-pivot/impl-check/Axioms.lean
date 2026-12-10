import Lean
import Linear

/-!
`#print axioms` for every theorem and definition of
`Linear/Simplex/Proofs/Dict.lean` and `Linear/Simplex/Proofs/Pivot.lean`, and
for the three declarations fix round 1 added or changed in the lemma library.
The lists for the two files are generated from their `theorem`/`def` lines.
The command at the end is the completeness check: it walks every declaration
Lean recorded for the modules (auxiliary ones included) and fails if any
depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`.
It walks the two new modules, and then the two library modules that fix
round 1 edited.

    nix develop -c lake env lean docs/process/proof-pivot/impl-check/Axioms.lean \
      > docs/process/proof-pivot/axioms.out 2>/dev/null

Lean writes its messages, errors included, to standard output; standard error
carries only the messages of `nix`.
-/

open Linear.Simplex


/-! ## `Dict.lean` -/

#print axioms DictValue.value
#print axioms Dict.Sat
#print axioms Dict.WellFormed
#print axioms Dict.extend
#print axioms Dict.WellFormedKeys
#print axioms DictValue.value_congr
#print axioms DictValue.value_zero
#print axioms DictValue.value_add_mul
#print axioms DictValue.value_update
#print axioms DictValue.value_single
#print axioms DictValue.value_le_constant
#print axioms DictValue.constant_le_value
#print axioms Dict.WellFormed.coeff_self
#print axioms Dict.WellFormed.not_mem_of_coeff_ne_zero
#print axioms Dict.WellFormed.not_mem_of_getElem?_eq_some
#print axioms Dict.WellFormedKeys.wellFormed
#print axioms Dict.extend_of_getElem?_eq_some
#print axioms Dict.extend_of_getElem?_eq_none
#print axioms Dict.extend_of_not_mem
#print axioms Dict.value_extend
#print axioms Dict.sat_extend
#print axioms Dict.extend_eq_self_of_sat
#print axioms Dict.sat_iff_eq_extend
#print axioms Dict.extend_congr
#print axioms Dict.eq_of_sat_of_agree
#print axioms Dict.extend_zero_of_getElem?_eq_some
#print axioms Dict.extend_zero_of_not_mem
#print axioms Dict.extend_zero
#print axioms Dict.extend_single_of_getElem?_eq_some
#print axioms Dict.extend_eq_of_sat_iff
#print axioms Dict.row_eq_of_sat_iff

/-! ## `Pivot.lean` -/

#print axioms pivot_sat_iff
#print axioms pivot_eq_ok
#print axioms pivot_eq_error_basic
#print axioms pivot_eq_error_nonbasic
#print axioms pivot_eq_ok_iff
#print axioms eq_updatedRows_of_pivot_eq_ok
#print axioms getElem?_updatedRows
#print axioms getElem?_updatedRows_self
#print axioms getElem?_updatedRows_eq_some_iff
#print axioms mem_updatedRows
#print axioms getElem?_of_pivot_eq_ok
#print axioms mem_of_pivot_eq_ok
#print axioms pivotEnteringRow_constant
#print axioms coeff_pivotEnteringRow
#print axioms mem_pivotEnteringRow
#print axioms substitute_constant
#print axioms coeff_substitute
#print axioms mem_substitute
#print axioms pivot_constant
#print axioms value_pivotEnteringRow
#print axioms value_pivotEnteringRow_of_coeff_eq_zero
#print axioms value_pivotEnteringRow_iff
#print axioms value_substitute
#print axioms value_substitute_of_eq
#print axioms sat_updatedRows_iff
#print axioms pivot_sat_of_sat
#print axioms sat_of_pivot_sat
#print axioms pivot_sat_iff
#print axioms pivot_sat_iff_of_wellFormed
#print axioms wellFormed_updatedRows
#print axioms pivot_wellFormed
#print axioms pivot_wellFormedKeys
#print axioms PivotCounterexamples.getElem?_singleRow
#print axioms PivotCounterexamples.sat_singleRow
#print axioms PivotCounterexamples.sat_updatedRows_singleRow
#print axioms PivotCounterexamples.rowC
#print axioms PivotCounterexamples.dictC
#print axioms PivotCounterexamples.dictC_getElem?
#print axioms PivotCounterexamples.rowC_getElem?
#print axioms PivotCounterexamples.rowC_coeff_leaving
#print axioms PivotCounterexamples.dictC_not_mem
#print axioms PivotCounterexamples.rowC_value
#print axioms PivotCounterexamples.pivotRowC_value
#print axioms PivotCounterexamples.hc0_needed_mp
#print axioms PivotCounterexamples.hc0_needed_mpr
#print axioms PivotCounterexamples.rowL
#print axioms PivotCounterexamples.dictL
#print axioms PivotCounterexamples.dictL_getElem?
#print axioms PivotCounterexamples.rowL_getElem?
#print axioms PivotCounterexamples.dictL_not_mem
#print axioms PivotCounterexamples.rowL_value
#print axioms PivotCounterexamples.pivotRowL_value
#print axioms PivotCounterexamples.hl_needed_mp
#print axioms PivotCounterexamples.hl_needed_mpr
#print axioms PivotCounterexamples.rowE0
#print axioms PivotCounterexamples.rowE1
#print axioms PivotCounterexamples.dictE
#print axioms PivotCounterexamples.dictE_getElem?
#print axioms PivotCounterexamples.dictE_getElem?_zero
#print axioms PivotCounterexamples.dictE_getElem?_one
#print axioms PivotCounterexamples.rowE0_getElem?
#print axioms PivotCounterexamples.rowE0_coeff_leaving
#print axioms PivotCounterexamples.he_needed

/-! ## Fix round 1: moved to `MapLemmas.lean`, and the use in `LinearExpr.lean` -/

#print axioms mem_of_getElem?_eq_some
#print axioms not_mem_of_getElem?_eq_none
#print axioms minKey?_filter_eq_some_coeff

/-! ## Completeness check -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let groups : List (String × List Name) :=
    [("Dict and Pivot", [`Linear.Simplex.Proofs.Dict, `Linear.Simplex.Proofs.Pivot]),
     ("MapLemmas and LinearExpr",
      [`Linear.Simplex.Proofs.MapLemmas, `Linear.Simplex.Proofs.LinearExpr])]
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
