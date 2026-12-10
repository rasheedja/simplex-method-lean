import Lean
import Linear

/-!
`#print axioms` for every theorem (and the two definitions) of
`Linear/Simplex/Proofs/MapLemmas.lean` and `Linear/Simplex/Proofs/LinearExpr.lean`.
The list below is generated from the `theorem`/`def` lines of the two files.
The command at the end is the completeness check: it walks every declaration
Lean recorded for the two modules (auxiliary ones included) and fails if any
depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`.

    nix develop -c lake env lean docs/process/proof-linear-expr/impl-check/Axioms.lean \
      > docs/process/proof-linear-expr/axioms.out 2>/dev/null

Lean writes its messages, errors included, to standard output; standard error
carries only the messages of `nix`.
-/

open Linear.Simplex

/-! ## `MapLemmas.lean` -/

#print axioms getElem?_insertWith
#print axioms getElem?_insertWith_self
#print axioms getElem?_insertWith_of_ne
#print axioms getElem_insertWith_self
#print axioms mem_insertWith
#print axioms mem_insertWith_self
#print axioms getElem?_withoutKeys
#print axioms mem_withoutKeys
#print axioms getElem_withoutKeys
#print axioms getElem?_restrictKeys
#print axioms mem_restrictKeys
#print axioms getElem_restrictKeys
#print axioms mem_keysSet
#print axioms mem_unions
#print axioms mem_unions_append
#print axioms mem_unions_map
#print axioms getElem?_foldl_alter_add
#print axioms getElem?_combineVarLitMapSums
#print axioms mem_combineVarLitMapSums
#print axioms mem_foldl_combineVarLitMapSums
#print axioms mem_foldVarLitMap
#print axioms mapAccumL_nil
#print axioms mapAccumL_cons
#print axioms length_mapAccumL
#print axioms mapAccumL_append
#print axioms mapAccumLM_nil
#print axioms mapAccumLM_cons
#print axioms mapAccumLM_nil_eq_ok
#print axioms mapAccumLM_cons_eq_ok
#print axioms length_of_mapAccumLM_eq_ok
#print axioms minimumBy_nil
#print axioms minimumBy_cons
#print axioms minimumBy_eq_none_iff
#print axioms foldl_minimumBy_mem
#print axioms minimumBy_mem
#print axioms foldl_minimumBy_not_lt
#print axioms minimumBy_not_lt
#print axioms signum_eq_zero_iff
#print axioms signum_eq_one_iff
#print axioms signum_eq_neg_one_iff
#print axioms signum_eq_signum_iff
#print axioms div_nonneg_of_signum_eq

/-! ## `LinearExpr.lean` -/

#print axioms sum_map_add
#print axioms sum_map_mul_left
#print axioms sum_map_neg
#print axioms sum_map_nonneg
#print axioms sum_map_eq_zero
#print axioms sum_map_eq_zero_iff_of_nonneg
#print axioms sum_map_single
#print axioms sum_map_eq_of_nodup_of_subset
#print axioms coeff
#print axioms coeff_eq_getElem?_getD
#print axioms coeff_of_getElem?_eq_some
#print axioms coeff_of_getElem?_eq_none
#print axioms coeff_of_not_mem
#print axioms mem_of_coeff_ne_zero
#print axioms getElem?_eq_some_coeff
#print axioms coeff_empty
#print axioms coeff_insert
#print axioms coeff_erase
#print axioms coeff_map
#print axioms coeff_map'
#print axioms coeff_filter
#print axioms coeff_alter
#print axioms coeff_insertWith_add
#print axioms coeff_withoutKeys
#print axioms coeff_restrictKeys
#print axioms coeff_combineVarLitMapSums
#print axioms coeff_foldl_combineVarLitMapSums
#print axioms coeff_foldVarLitMap
#print axioms evalLinear_eq_sum_keys
#print axioms evalLinear_eq_sum_of_nodup
#print axioms le_foldl_max
#print axioms le_foldl_max_of_mem
#print axioms keyBound
#print axioms lt_keyBound
#print axioms evalLinear_eq_sum_range
#print axioms evalLinear_congr_coeff
#print axioms evalLinear_add_of_coeff
#print axioms evalLinear_mul_of_coeff
#print axioms evalLinear_single_of_coeff
#print axioms evalLinear_empty
#print axioms evalLinear_eq_zero_of_coeff
#print axioms evalLinear_nonneg
#print axioms evalLinear_nonpos
#print axioms evalLinear_singleton
#print axioms evalLinear_insert
#print axioms evalLinear_insert_of_not_mem
#print axioms evalLinear_erase
#print axioms evalLinear_erase_of_not_mem
#print axioms evalLinear_map_of_linear
#print axioms evalLinear_map_mul_left
#print axioms evalLinear_map_mul_right
#print axioms evalLinear_map_div
#print axioms evalLinear_map_neg
#print axioms evalLinear_map_neg_div
#print axioms evalLinear_map_id
#print axioms evalLinear_map_zero
#print axioms evalLinear_combineVarLitMapSums
#print axioms evalLinear_foldl_combineVarLitMapSums
#print axioms evalLinear_foldVarLitMap
#print axioms evalLinear_insertWith_add
#print axioms evalLinear_withoutKeys_add_restrictKeys
#print axioms evalLinear_withoutKeys_of_coeff_eq_zero
#print axioms evalLinear_congr
#print axioms evalLinear_congr_of_mem
#print axioms evalLinear_zero
#print axioms evalLinear_restrictKeys_of_assignment_eq_zero
#print axioms evalLinear_withoutKeys_of_assignment_eq_zero
#print axioms evalLinear_add_mul
#print axioms evalLinear_update
#print axioms evalLinear_update_of_not_mem
#print axioms assignmentOf_eq_coeff
#print axioms getD_zero_eq_assignmentOf
#print axioms assignmentOf_empty
#print axioms assignmentOf_insert
#print axioms assignmentOf_erase
#print axioms assignmentOf_restrictKeys
#print axioms assignmentOf_withoutKeys
#print axioms assignmentOf_insert_eq_update
#print axioms assignmentOf_erase_eq_update
#print axioms foldr_eq_add_evalLinear
#print axioms toList_all_eq_zero_iff
#print axioms minKey?_filter_eq_some
#print axioms minKey?_filter_eq_none
#print axioms minKey?_filter_eq_some_coeff
#print axioms coeff_eq_zero_of_minKey?_filter_eq_none

/-! ## Completeness check -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := [`Linear.Simplex.Proofs.MapLemmas, `Linear.Simplex.Proofs.LinearExpr]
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
  IO.println s!"checked {theorems} theorems and {others} other declarations of the two modules"
  if bad.isEmpty then
    IO.println "all depend on at most propext, Classical.choice, Quot.sound"
  else
    throwError "declarations with other axioms: {bad}"
