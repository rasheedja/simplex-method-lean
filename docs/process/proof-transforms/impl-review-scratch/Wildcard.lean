import Linear

/-!
# Implementation review, point 5: the two `simp only [*, ↓reduceIte]`

    nix develop -c lake env lean docs/process/proof-transforms/impl-review-scratch/Wildcard.lean

`isOptimal_decode` and `isUnbounded_of_preprocess` end in
`split at h <;> simp only [*, ↓reduceIte] <;> grind`. The `*` is there for
the anonymous hypothesis `split` introduces. Both proofs below are the
library's, with the last line replaced by one that names that hypothesis.
-/

set_option autoImplicit false

open Std

namespace Linear.Simplex.ImplReview

open Linear.Simplex

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {y : Assignment}
    (hy : IsOptimalNonneg tObjs tCs tObj y) : IsOptimal dm objs cs obj (decode ts y) := by
  obtain ⟨hobj, rfl⟩ := of_mem_zip_preprocess h hpair
  refine ⟨feasible_decode h hy.1, fun x hx => ?_⟩
  obtain ⟨y', hy', hagree⟩ := exists_feasibleNonneg_decode_eq h hx
  have hbest := hy.2 y' hy'
  rw [noWorse_iff] at hbest ⊢
  rw [isMax_foldr_applyTransformToObjective] at hbest
  rw [← value_congr_of_mentions hagree hobj, value_decode_preprocess h hobj y,
    value_decode_preprocess h hobj y']
  by_cases hmax : isMax obj = true <;> simp only [hmax, ↓reduceIte] at hbest ⊢ <;> grind

example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs)
    (hu : IsUnboundedNonneg tObjs tCs tObj) : IsUnbounded dm objs cs obj := by
  obtain ⟨hobj, rfl⟩ := of_mem_zip_preprocess h hpair
  intro bound
  obtain ⟨y, hy, hbeat⟩ := hu (bound - obj.value (decode ts (fun _ => 0)))
  refine ⟨decode ts y, feasible_decode h hy, ?_⟩
  rw [beats_iff] at hbeat ⊢
  rw [isMax_foldr_applyTransformToObjective] at hbeat
  rw [value_decode_preprocess h hobj y]
  by_cases hmax : isMax obj = true <;> simp only [hmax, ↓reduceIte] at hbeat ⊢ <;> grind

end Linear.Simplex.ImplReview
