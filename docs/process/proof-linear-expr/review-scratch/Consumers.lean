import Linear

/-!
Review round 1, item 3 (usability): the hardest consumers in
`Solver/TwoPhase.lean`, proved with the library only. Solver definitions are
unfolded; `evalLinear`, `foldl`, `toList` and the `Util` stand-ins are not.

    nix develop -c lake env lean docs/process/proof-linear-expr/review-scratch/Consumers.lean
-/

set_option autoImplicit false

namespace ReviewConsumers

open Linear.Simplex Std

/-- What a dictionary row says about an assignment: `basic = constant + varMapSum`. -/
def RowHolds (x : Assignment) (basic : Var) (row : DictValue) : Prop :=
  x basic = row.constant + evalLinear row.varMapSum x

/-! ## (a) `pivot.pivotEnteringRow` and `pivot.substitute` -/

/-- The value of the new pivot row, in terms of the old leaving row. Bare `simp`. -/
theorem evalLinear_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum)
    (x : Assignment) :
    evalLinear (pivot.pivotEnteringRow l e row c).varMapSum x
      = (evalLinear row.varMapSum x - coeff row.varMapSum e * x e
          + (-1 - (if e = l then 0 else coeff row.varMapSum l)) * x l) / (-c) := by
  simp [pivot.pivotEnteringRow, pivot.filterOutEnteringVarTerm,
    pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff]

/-- The same with `simp only`, as a later proof would write it. -/
example (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment) :
    evalLinear (pivot.pivotEnteringRow l e row c).varMapSum x
      = (evalLinear row.varMapSum x - coeff row.varMapSum e * x e
          + (-1 - (if e = l then 0 else coeff row.varMapSum l)) * x l) / (-c) := by
  simp only [pivot.pivotEnteringRow, pivot.filterOutEnteringVarTerm,
    pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff, evalLinear_map_div,
    evalLinear_insert, evalLinear_erase, coeff_erase]

/-- With the named function left folded: `evalLinear_map_of_linear`. -/
example (row : VarLitMapSum) (c : SimplexNum) (x : Assignment) :
    evalLinear
      (row.map (fun _ coeff => pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff c coeff)) x
      = (-c)⁻¹ * evalLinear row x :=
  evalLinear_map_of_linear row _ (-c)⁻¹
    (fun v => by
      rw [pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff, Rat.div_def, Rat.mul_comm]) x

/-- The pivot row says about `e` what the leaving row said about `l`. -/
theorem rowHolds_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment)
    (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0) (hl : l ∉ row.varMapSum) :
    RowHolds x e (pivot.pivotEnteringRow l e row c) ↔ RowHolds x l row := by
  have hel : e ≠ l := fun h => hl (h ▸ (TreeMap.mem_iff_isSome_getElem?.mpr (by rw [hc]; rfl)))
  unfold RowHolds
  rw [evalLinear_pivotEnteringRow, coeff_of_getElem?_eq_some hc, coeff_of_not_mem hl]
  simp only [pivot.pivotEnteringRow, pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff,
    hel, ↓reduceIte]
  grind

/-- The value of a substituted row: the old value plus `s` times the pivot equation's defect. -/
theorem value_substitute (e : Var) (p row : DictValue) (x : Assignment) :
    (pivot.substitute e p row).constant + evalLinear (pivot.substitute e p row).varMapSum x
      = row.constant + evalLinear row.varMapSum x
        + coeff row.varMapSum e * (p.constant + evalLinear p.varMapSum x - x e) := by
  unfold pivot.substitute
  split
  · rename_i s hs
    simp [pivot.filterOutEnteringVarTerm, coeff_of_getElem?_eq_some hs]
    grind
  · rename_i hs
    rw [coeff_of_getElem?_eq_none hs]
    grind

/-- Substitution keeps a row true, given the pivot equation. -/
theorem rowHolds_substitute (e b : Var) (p row : DictValue) (x : Assignment)
    (hp : RowHolds x e p) : RowHolds x b (pivot.substitute e p row) ↔ RowHolds x b row := by
  unfold RowHolds at *
  rw [value_substitute, hp]
  grind

/-- `substitute` applied to the real pivot row: a `map` of a `map`. Does bare `simp` still land? -/
example (l e : Var) (rowL row : DictValue) (c s : SimplexNum) (x : Assignment)
    (hs : row.varMapSum[e]? = some s) :
    evalLinear (pivot.substitute e (pivot.pivotEnteringRow l e rowL c) row).varMapSum x
      = s * ((evalLinear rowL.varMapSum x - coeff rowL.varMapSum e * x e
            + (-1 - (if e = l then 0 else coeff rowL.varMapSum l)) * x l) / (-c))
        + (evalLinear row.varMapSum x - s * x e) := by
  simp [pivot.substitute, hs, pivot.pivotEnteringRow, pivot.filterOutEnteringVarTerm,
    pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff, coeff_of_getElem?_eq_some hs]

/-! ## (b) `shiftVarInMap` and `splitVarInMap` -/

/-- No freshness hypothesis at all: the general formula. -/
theorem evalLinear_shiftVarInMap (old new : Var) (shift : SimplexNum) (m : VarLitMapSum)
    (x : Assignment) :
    evalLinear (shiftVarInMap old new shift m).1 x
      = if old ∈ m then
          evalLinear m x - coeff m old * x old
            + (coeff m old - (if old = new then 0 else coeff m new)) * x new
        else evalLinear m x := by
  unfold shiftVarInMap
  split
  · rename_i hc
    have : old ∉ m := by rw [TreeMap.mem_iff_isSome_getElem?, hc]; exact Bool.false_ne_true
    simp [this]
  · rename_i c hc
    have : old ∈ m := by rw [TreeMap.mem_iff_isSome_getElem?, hc]; rfl
    simp [this, coeff_of_getElem?_eq_some hc]

theorem shiftVarInMap_snd (old new : Var) (shift : SimplexNum) (m : VarLitMapSum) :
    (shiftVarInMap old new shift m).2 = coeff m old * shift := by
  unfold shiftVarInMap
  split
  · rename_i hc; rw [coeff_of_getElem?_eq_none hc]; grind
  · rename_i c hc; rw [coeff_of_getElem?_eq_some hc]

/-- The form the transform proof wants: with a fresh `new`, a solution `y` of the shifted
problem, read back through `x old = y new + shift`, gives the old value. -/
theorem evalLinear_shiftVarInMap_back (old new : Var) (shift : SimplexNum) (m : VarLitMapSum)
    (y : Assignment) (hne : old ≠ new) (hnew : new ∉ m) :
    evalLinear m (fun v => if v = old then y new + shift else y v)
      = evalLinear (shiftVarInMap old new shift m).1 y + (shiftVarInMap old new shift m).2 := by
  rw [evalLinear_update, evalLinear_shiftVarInMap, shiftVarInMap_snd, coeff_of_not_mem hnew]
  by_cases h : old ∈ m
  · simp only [h, hne, ↓reduceIte]; grind
  · simp only [h, ↓reduceIte, coeff_of_not_mem h]; grind

theorem evalLinear_splitVarInMap (old pos neg : Var) (m : VarLitMapSum) (x : Assignment)
    (h1 : old ≠ pos) (h2 : old ≠ neg) (h3 : pos ≠ neg) (hpos : pos ∉ m) (hneg : neg ∉ m) :
    evalLinear (splitVarInMap old pos neg m) x
      = evalLinear m x + coeff m old * (x pos - x neg - x old) := by
  unfold splitVarInMap
  split
  · rename_i hc
    rw [coeff_of_getElem?_eq_none hc]; grind
  · rename_i c hc
    simp [coeff_of_getElem?_eq_some hc, coeff_of_not_mem hpos, coeff_of_not_mem hneg, h1, h2,
      h3.symm]
    grind

/-! ## (c) `phase2ObjectiveRow` through `foldr_eq_add_evalLinear` -/

theorem evalLinear_signedObjective (obj : ObjectiveFunction) (x : Assignment) :
    evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
      = if isMax obj then obj.value x else -obj.value x := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective ObjectiveFunction.value
  split <;> simp

/-- At any assignment satisfying the rows of the dictionary, the phase-two objective row has the
value of the signed objective. -/
theorem value_phase2ObjectiveRow (obj : ObjectiveFunction) (dict : Dict) (x : Assignment)
    (hx : ∀ v row, dict[v]? = some row → RowHolds x v row) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj dict).constant
        + evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow obj dict).varMapSum x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow
  -- `rw [foldr_eq_add_evalLinear ..]` does not fire: with `val` a lambda the goal is the
  -- beta-reduced form, which `rw` cannot match against `val (foldr ..)`. `refine .. .trans` does.
  refine (foldr_eq_add_evalLinear _ _ _
    (fun row : DictValue => row.constant + evalLinear row.varMapSum x) x
    ?_).trans ?_
  · intro v c acc
    unfold optimizeFeasibleSystem.phase2ObjectiveRow.substitute
    split
    · simp only [evalLinear_insertWith_add]; grind
    · rename_i row hrow
      have := hx v row hrow
      unfold RowHolds at this
      simp only [evalLinear_combineVarLitMapSums, evalLinear_map_mul_right]
      grind
  · simp only [evalLinear_empty]; grind

/-! ## (d) Optimality from `minKey?_filter_eq_none`, entering variable from `_eq_some` -/

theorem coeff_nonpos_of_no_entering (expr : VarLitMapSum)
    (h : (expr.filter (fun _ coeff => coeff > 0)).minKey? = none) (v : Var) :
    coeff expr v ≤ 0 := by
  cases hc : expr[v]? with
  | none => rw [coeff_of_getElem?_eq_none hc]; exact Rat.le_refl
  | some c =>
    rw [coeff_of_getElem?_eq_some hc]
    have := minKey?_filter_eq_none expr _ h v c hc
    simp only [gt_iff_lt, decide_eq_false_iff_not] at this
    exact Rat.not_lt.mp this

theorem coeff_pos_of_entering (expr : VarLitMapSum) (k : Var)
    (h : (expr.filter (fun _ coeff => coeff > 0)).minKey? = some k) : 0 < coeff expr k := by
  obtain ⟨c, hc, hp⟩ := minKey?_filter_eq_some expr _ k h
  rw [coeff_of_getElem?_eq_some hc]
  simpa only [gt_iff_lt, decide_eq_true_eq] using hp

/-- The selection of `removeBasic`: `withoutKeys` under the `filter`. -/
theorem removeBasic_some (row : VarLitMapSum) (S : TreeSet Var) (e : Var)
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = some e) :
    e ∉ S ∧ ∃ c, row[e]? = some c ∧ c ≠ 0 := by
  obtain ⟨c, hc, hp⟩ := minKey?_filter_eq_some _ _ e h
  rw [getElem?_withoutKeys] at hc
  by_cases he : e ∈ S
  · simp only [he, ↓reduceIte] at hc; cases hc
  · simp only [he, ↓reduceIte] at hc
    exact ⟨he, c, hc, by simpa only [bne_iff_ne, ne_eq] using hp⟩

theorem removeBasic_none (row : VarLitMapSum) (S : TreeSet Var) (x : Assignment)
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = none)
    (hx : ∀ v ∈ S, x v = 0) : evalLinear row x = 0 := by
  rw [← evalLinear_withoutKeys_of_assignment_eq_zero row S x hx]
  apply evalLinear_eq_zero_of_coeff
  intro v
  cases hc : (withoutKeys row S)[v]? with
  | none => exact coeff_of_getElem?_eq_none hc
  | some c =>
    rw [coeff_of_getElem?_eq_some hc]
    have := minKey?_filter_eq_none _ _ h v c hc
    simpa only [bne_eq_false_iff_eq, beq_iff_eq] using this

/-! ### The optimality condition itself needs a sign lemma the library does not have -/

/-- Not in the library: a sum of non-positive terms. -/
theorem sum_map_nonpos {α : Type} (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, f a ≤ 0) :
    (l.map f).sum ≤ 0 := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Not in the library: the value is non-positive when every term is. Proved through the spine. -/
theorem evalLinear_nonpos (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v * x v ≤ 0) : evalLinear expr x ≤ 0 := by
  rw [evalLinear_eq_sum_range expr x _ (Nat.le_refl _)]
  exact sum_map_nonpos _ _ (fun v _ => h v)

/-- Optimality as the pivot proof uses it: no entering variable, and a non-negative point. -/
theorem evalLinear_nonpos_of_no_entering (expr : VarLitMapSum) (y : Assignment)
    (h : (expr.filter (fun _ coeff => coeff > 0)).minKey? = none) (hy : ∀ v, 0 ≤ y v) :
    evalLinear expr y ≤ 0 := by
  apply evalLinear_nonpos
  intro v
  have h1 := coeff_nonpos_of_no_entering expr h v
  have h2 := hy v
  have := Rat.mul_nonneg (a := -coeff expr v) (b := y v) (by grind) h2
  grind

/-! ## Further consumers -/

/-- `isConstantConstraint`. -/
example (c : PolyConstraint) (h : isConstantConstraint c = true) (x : Assignment) :
    evalLinear c.lhs x = 0 :=
  evalLinear_eq_zero_of_coeff _ x ((toList_all_eq_zero_iff _).mp h)

/-- `toTableauRow` keeps the basic variable: the dictionary constant is non-negative. -/
example (r basicVarCoeff : SimplexNum)
    (h : ¬(r ≠ 0 ∧ signum basicVarCoeff ≠ signum r)) : 0 ≤ r / basicVarCoeff :=
  div_nonneg_of_signum_eq _ _ h

/-- `tableauInDictionaryForm`: one row, with a nonzero basic coefficient. -/
example (lhs : VarLitMapSum) (b : Var) (k rhs : SimplexNum) (x : Assignment)
    (hk : lhs[b]? = some k) (hk0 : k ≠ 0) :
    x b = rhs / k + evalLinear ((lhs.erase b).map (fun _ c => (-c) / k)) x
      ↔ evalLinear lhs x = rhs := by
  simp [coeff_of_getElem?_eq_some hk]
  grind

/-- `withSlackVar` / `artificialRow`: a fresh variable. -/
example (v : VarLitMapSum) (s : Var) (c : SimplexNum) (x : Assignment) (hs : s ∉ v) :
    evalLinear (v.insert s c) x = evalLinear v x + c * x s :=
  evalLinear_insert_of_not_mem v s c x hs

/-- `unapplyTransformToVarMap`, the `split` case: the solver reads values with `getD _ 0`. -/
example (valMap : VarLitMap) (orig pos neg v : Var) :
    assignmentOf (unapplyTransformToVarMap (.split orig pos neg) valMap) v
      = if orig = v then assignmentOf valMap pos - assignmentOf valMap neg
        else if pos = v then 0 else if neg = v then 0 else assignmentOf valMap v := by
  simp [unapplyTransformToVarMap]
  rfl

/-- `applyFixToConstraint`: the left-hand side. -/
example (lhs : VarLitMapSum) (f : Var) (value c : SimplexNum) (x : Assignment)
    (hc : lhs[f]? = some c) (hx : x f = value) :
    evalLinear (lhs.erase f) x = evalLinear lhs x - c * value := by
  simp [coeff_of_getElem?_eq_some hc, hx]

end ReviewConsumers

namespace ReviewConsumers
open Linear.Simplex Std

/-- `getElem?_insertWith_of_ne` on `Var`: the hypothesis is stated with `compare`. -/
example (f : SimplexNum → SimplexNum → SimplexNum) (k k' : Var) (c : SimplexNum) (m : VarLitMap)
    (h : k ≠ k') : (insertWith f k c m)[k']? = m[k']? :=
  getElem?_insertWith_of_ne f k k' c m (by simpa using h)

end ReviewConsumers
