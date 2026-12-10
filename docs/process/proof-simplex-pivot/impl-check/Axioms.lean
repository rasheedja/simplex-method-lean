import Lean
import Linear

/-!
`#print axioms` for every definition and theorem of
`Linear/Simplex/Proofs/Feasible.lean` and
`Linear/Simplex/Proofs/SimplexPivot.lean`, and for the three lemmas this
branch added to the lemma library. The lists for the two files are generated
from their `theorem`/`def`/`structure` lines. The command at the end is the
completeness check: it walks every declaration Lean recorded for the modules
(auxiliary ones included) and fails if any depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound`. It walks the two new modules, and
then the two library modules this branch edited.

    nix develop -c lake env lean docs/process/proof-simplex-pivot/impl-check/Axioms.lean \
      > docs/process/proof-simplex-pivot/axioms.out 2>/dev/null

Lean writes its messages, errors included, to standard output; standard error
carries only the messages of `nix`.
-/

open Linear.Simplex


/-! ## `Feasible.lean` -/

#print axioms Dict.Feasible
#print axioms Dict.FeasiblePoint
#print axioms Dict.FeasiblePoint.sat
#print axioms Dict.FeasiblePoint.nonneg
#print axioms Dict.feasiblePoint_congr
#print axioms Dict.Feasible.feasiblePoint_extend_zero
#print axioms Dict.FeasiblePoint.le_constant
#print axioms exists_nonneg_lt_add_mul
#print axioms Dict.Feasible.feasiblePoint_extend_single
#print axioms Dict.Feasible.exists_feasiblePoint_gt

/-! ## `SimplexPivot.lean` -/

#print axioms ratioLt_irrefl
#print axioms ratioLt_trans
#print axioms mem_ratios
#print axioms ratioTest_eq_some
#print axioms ratioTest_eq_none
#print axioms coeff_pos_of_minKey?_filter_eq_some
#print axioms coeff_nonpos_of_minKey?_filter_eq_none
#print axioms pivot_feasible
#print axioms pivot_feasible_of_constant_eq_zero
#print axioms add_mul_nonneg_of_le_div
#print axioms simplexPivot_step
#print axioms exists_objectiveRow_of_simplexPivot_eq_ok
#print axioms simplexPivot_some
#print axioms simplexPivot_none
#print axioms simplexPivot_error
#print axioms simplexPivot_optimal
#print axioms simplexPivot_unbounded

/-! ## Added to the lemma library: `MapLemmas.lean` and `LinearExpr.lean` -/

#print axioms le_div_iff_mul_le
#print axioms div_nonneg_of_pos
#print axioms getElem?_eq_some_coeff_of_coeff_ne_zero

/-! ## Completeness check -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let groups : List (String × List Name) :=
    [("Feasible and SimplexPivot",
      [`Linear.Simplex.Proofs.Feasible, `Linear.Simplex.Proofs.SimplexPivot]),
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
