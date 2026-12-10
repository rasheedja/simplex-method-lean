import Lean
import Linear

/-!
`#print axioms` for every definition and theorem of the three files this
branch adds (`Proofs/Nonneg.lean`, `Proofs/Transforms.lean`,
`Proofs/Preprocess.lean`) and for the lemmas it adds to
`Proofs/MapLemmas.lean` and `Proofs/LinearExpr.lean`. The lists for the new
files are generated from their `theorem`/`def`/`inductive`/`structure` lines.
The command at the end is the completeness check: it walks every declaration
Lean recorded for the five modules (auxiliary ones included) and fails if any
depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`.

    nix develop -c lake env lean docs/process/proof-transforms/impl-check/Axioms.lean \
      > docs/process/proof-transforms/axioms.out 2>/dev/null

Lean writes its messages, errors included, to standard output; standard error
carries only the messages of `nix`.
-/

open Linear.Simplex

/-! ## `Nonneg.lean` -/

#print axioms FeasibleNonneg
#print axioms IsOptimalNonneg
#print axioms IsUnboundedNonneg
#print axioms mem_collectAllVars
#print axioms value_congr_of_mentions
#print axioms feasible_congr
#print axioms isOptimal_congr
#print axioms FeasibleNonneg.congr
#print axioms feasible_iff_feasibleNonneg
#print axioms isOptimal_iff_isOptimalNonneg
#print axioms isUnbounded_iff_isUnboundedNonneg
#print axioms feasibleNonneg_of_nonneg
#print axioms feasibleNonneg_of_nonneg_of_ne
#print axioms FeasibleNonneg.of_objs
#print axioms FeasibleNonneg.exists_nonneg
#print axioms isOptimalNonneg_of_forall_nonneg
#print axioms isUnboundedNonneg_of_forall_exists_nonneg

/-! ## `Transforms.lean` -/

#print axioms VarTransform.decode
#print axioms decode
#print axioms transformObjectives
#print axioms transformConstraints
#print axioms VarTransform.Fresh
#print axioms FreshFor
#print axioms VarTransform.BoundHolds
#print axioms BoundsHold
#print axioms lhs_withLhs
#print axioms rhs_withLhs
#print axioms lhs_withRhs
#print axioms rhs_withRhs
#print axioms constraintKind_withLhs
#print axioms constraintKind_withRhs
#print axioms objective_withObjective
#print axioms isMax_withObjective
#print axioms shiftVarInMap_snd
#print axioms mem_shiftVarInMap
#print axioms evalLinear_shiftVarInMap
#print axioms mem_splitVarInMap
#print axioms evalLinear_splitVarInMap
#print axioms lhs_applyShiftToConstraint
#print axioms lhs_applySplitToConstraint
#print axioms mem_lhs_applyFixToConstraint
#print axioms holds_applyShiftToConstraint
#print axioms holds_applySplitToConstraint
#print axioms holds_applyFixToConstraint
#print axioms coeff_objective_of_not_mentions
#print axioms coeff_lhs_of_not_mentions
#print axioms holds_applyTransformToConstraints
#print axioms isMax_applyTransformToObjective
#print axioms value_decode_one
#print axioms value_decode_one_origin
#print axioms mentions_map_subst
#print axioms applyTransformToObjective_addUpperBound
#print axioms applyTransformToObjective_shift
#print axioms applyTransformToObjective_split
#print axioms applyTransformToObjective_fix
#print axioms mentions_applyTransform
#print axioms decode_nil
#print axioms decode_cons
#print axioms decode_append
#print axioms transformConstraints_nil
#print axioms transformConstraints_cons
#print axioms transformConstraints_append
#print axioms transformObjectives_nil
#print axioms transformObjectives_cons
#print axioms transformObjectives_append
#print axioms mentions_cons
#print axioms freshFor_append
#print axioms boundsHold_append
#print axioms isMax_foldr_applyTransformToObjective
#print axioms holds_transformConstraints
#print axioms value_decode

/-! ## `Preprocess.lean` -/

#print axioms feasible_decode
#print axioms exists_feasibleNonneg_decode_eq
#print axioms postprocess_eq_optimal
#print axioms VarTransform.encode
#print axioms encode
#print axioms encode_nil
#print axioms encode_cons
#print axioms Block
#print axioms block_getTransform
#print axioms Block.decode_of_ne
#print axioms Block.mentions_iff
#print axioms Block.mentions_lt
#print axioms Block.lowerBound_of_mentions
#print axioms Block.freshFor
#print axioms Block.contains_decode
#print axioms Block.encode_of_not_fresh
#print axioms Block.encode_nonneg
#print axioms Block.decode_of_encode
#print axioms Block.assignmentOf_unapply
#print axioms GenInv
#print axioms unapplyTransformsToVarMap_append
#print axioms genInv_nil
#print axioms GenInv.step
#print axioms foldr_generateTransform_cons
#print axioms genInv_foldr
#print axioms preprocess_eq
#print axioms length_of_preprocess
#print axioms genInv_preprocess
#print axioms value_decode_preprocess
#print axioms assignmentOf_unapplyTransformsToVarMap
#print axioms mentions_of_mentions_preprocess
#print axioms lowerBound_of_mentions_preprocess
#print axioms mem_zip_map
#print axioms of_mem_zip_preprocess
#print axioms not_feasible_of_preprocess
#print axioms isOptimal_decode
#print axioms isUnbounded_of_preprocess
#print axioms postprocess_optimal
#print axioms postprocess_unbounded

/-! ## Added to `MapLemmas.lean` -/

#print axioms le_max?_getD
#print axioms nodup_toList_treeSet

/-! ## Added to `LinearExpr.lean` -/

#print axioms holds_iff_of_sub_eq
#print axioms holds_congr
#print axioms noWorse_iff
#print axioms beats_iff

/-! ## Completeness check -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let groups : List (String × List Name) :=
    [("Nonneg", [`Linear.Simplex.Proofs.Nonneg]),
     ("Transforms", [`Linear.Simplex.Proofs.Transforms]),
     ("Preprocess", [`Linear.Simplex.Proofs.Preprocess]),
     ("MapLemmas", [`Linear.Simplex.Proofs.MapLemmas]),
     ("LinearExpr", [`Linear.Simplex.Proofs.LinearExpr])]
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
