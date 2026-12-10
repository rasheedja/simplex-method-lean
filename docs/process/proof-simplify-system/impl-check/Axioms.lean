import Lean
import Linear

/-!
`#print axioms` for every definition and theorem of
`Linear/Simplex/Proofs/SimplifySystem.lean`, and for the lemma this branch
added to `Linear/Simplex/Proofs/MapLemmas.lean`. The list for the new file is
generated from its `theorem`/`def`/`structure` lines. The command at the end
is the completeness check: it walks every declaration Lean recorded for the
new module and for `MapLemmas` (auxiliary ones included) and fails if any
depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`.

    nix develop -c lake env lean docs/process/proof-simplify-system/impl-check/Axioms.lean \
      > docs/process/proof-simplify-system/axioms.out 2>/dev/null

Lean writes its messages, errors included, to standard output; standard error
carries only the messages of `nix`.
-/

open Linear.Simplex

/-! ## `SimplifySystem.lean` -/

#print axioms RelationKind.Rel
#print axioms holds_iff_rel
#print axioms RelationKind.rel_of_eq
#print axioms RelationKind.eq_of_rel_of_rel
#print axioms rhs_eq_of_constraintKey_eq
#print axioms evalLinear_eq_of_constraintKey_eq
#print axioms holds_iff_of_constraintKey_eq_of_constraintKind_eq
#print axioms holds_of_constraintKey_eq_of_eq_holds
#print axioms eq_holds_of_constraintKey_eq_of_constraintKind_ne
#print axioms singleRelationSummary_otherKindPresent
#print axioms mergeRelationSummary_firstKind
#print axioms mergeRelationSummary_otherKindPresent
#print axioms SummaryOf
#print axioms SummaryOf.append_of_ne
#print axioms summaryOf_singleRelationSummary
#print axioms SummaryOf.append_merge
#print axioms SummariesInv
#print axioms summariesInv_step
#print axioms summariesInv_foldl
#print axioms summariesInv_summaries
#print axioms exists_summaryOf_of_mem
#print axioms firstOccurrence_eq_eq
#print axioms firstOccurrence_eq_self
#print axioms of_mem_emitted
#print axioms emitted_zero
#print axioms getD_summaries_of_getElem?_eq_some
#print axioms emitAtKey_snd
#print axioms emitAtKey_fst
#print axioms emitAtKey_snd_of_getElem?_eq_some
#print axioms emitAtKey_fst_of_constraintKind_ne
#print axioms getD_emitAtKey_fst_of_ne
#print axioms holds_of_mem_emitAtKey
#print axioms exists_firstOccurrence_mem
#print axioms holds_of_mem_simplifySystem
#print axioms holds_of_simplifySystem_holds
#print axioms simplifySystem_holds_iff
#print axioms mem_simplifySystem
#print axioms lhs_rhs_of_mem_simplifySystem
#print axioms isConstantConstraint_iff
#print axioms evalLinear_lhs_of_isConstantConstraint
#print axioms holds_iff_of_isConstantConstraint
#print axioms isContradiction_iff_not_rel
#print axioms isContradiction_iff_not_holds
#print axioms holds_iff_isContradiction_eq_false
#print axioms mem_contradictingConstantConstraints
#print axioms not_holds_of_contradictingConstantConstraints_ne_nil
#print axioms mem_variableConstraints
#print axioms variableConstraints_holds_iff
#print axioms exists_coeff_ne_zero_of_mem_variableConstraints
#print axioms mem_lhs_of_mem_variableConstraints

/-! ## Added to `MapLemmas.lean` -/

#print axioms mem_mapAccumL_snd

/-! ## Completeness check -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let groups : List (String × List Name) :=
    [("SimplifySystem", [`Linear.Simplex.Proofs.SimplifySystem]),
     ("MapLemmas", [`Linear.Simplex.Proofs.MapLemmas])]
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
