import Linear

/-!
Implementor's usage check for `Proofs/MapLemmas.lean` and `Proofs/LinearExpr.lean`:
the library applied to the shapes `TwoPhase.lean` writes, the `simp` set, the
name clashes with `SpecSanity`, and the counterexamples behind the hypotheses.
Nothing here is part of the library.

    nix develop -c lake env lean docs/process/proof-linear-expr/impl-check/Usage.lean

Expected output: no errors, no warnings.
-/

namespace UsageCheck

open Linear.Simplex Std

/-! ## Names: the plain names mean the new lemmas; `evalLinear_eq_sum` is one lemma -/

example (x : Assignment) : evalLinear ∅ x = 0 := evalLinear_empty x
example (expr : VarLitMapSum) (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear (expr.insert v c) x = evalLinear expr x + (c - coeff expr v) * x v :=
  evalLinear_insert expr v c x
example (expr : VarLitMapSum) (x y : Assignment) (h : ∀ v, coeff expr v ≠ 0 → x v = y v) :
    evalLinear expr x = evalLinear expr y := evalLinear_congr expr x y h

-- The exported name and the `SpecSanity` name are the same declaration, so
-- opening both namespaces does not make `evalLinear_eq_sum` ambiguous.
section
open Linear.Simplex.SpecSanity
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear expr x = (expr.toList.map (fun p => p.2 * x p.1)).sum := by
  rw [evalLinear_eq_sum]
end

/-! ## The `simp` set on the solver's shapes -/

-- The singleton of `applyTransformToConstraints` (`evalLinear_singleton` wins over
-- `evalLinear_insert`).
example (v : Var) (x : Assignment) : evalLinear ((∅ : VarLitMapSum).insert v 1) x = 1 * x v := by
  simp

-- `phase2ObjectiveRow.substitute` writes `fun new old => new + old`.
example (expr : VarLitMapSum) (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear (insertWith (fun new old => new + old) v c expr) x = evalLinear expr x + c * x v := by
  simp

-- `pivot.substitute`: scale, combine, erase.
example (row pivotRow : VarLitMapSum) (e : Var) (k : SimplexNum) (x : Assignment) :
    evalLinear (combineVarLitMapSums (pivotRow.map (fun _ coeff => k * coeff)) (row.erase e)) x
      = k * evalLinear pivotRow x + (evalLinear row x - coeff row e * x e) := by
  simp

-- `pivot.pivotEnteringRow`: the map's function is a named definition.
example (l e : Var) (row : VarLitMapSum) (ec : SimplexNum) (x : Assignment) :
    evalLinear
      (((pivot.filterOutEnteringVarTerm e row).insert l (-1)).map
        (fun _ coeff => pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff ec coeff)) x
      = (evalLinear row x - coeff row e * x e
          + (-1 - (if e = l then 0 else coeff row l)) * x l) / (-ec) := by
  simp only [pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff,
    pivot.filterOutEnteringVarTerm, evalLinear_map_div, evalLinear_insert, evalLinear_erase,
    coeff_erase]

-- `createArtificialObjectiveRow`: negate a row without its artificial variables.
example (row : VarLitMapSum) (ks : TreeSet Var) (x : Assignment) (h : ∀ v ∈ ks, x v = 0) :
    evalLinear ((withoutKeys row ks).map (fun _ coeff => -coeff)) x = -evalLinear row x := by
  rw [evalLinear_map_neg, evalLinear_withoutKeys_of_assignment_eq_zero row ks x h]

-- `tableauInDictionaryForm`.
example (lhs : VarLitMapSum) (b : Var) (k : SimplexNum) (x : Assignment) :
    evalLinear ((lhs.erase b).map (fun _ c => (-c) / k)) x
      = -(evalLinear lhs x - coeff lhs b * x b) / k := by
  simp

-- Membership through the stand-ins.
example (m : VarLitMapSum) (d : Dict) (ks : TreeSet Var) (k : Var) :
    (k ∈ withoutKeys m ks ↔ k ∈ m ∧ k ∉ ks) ∧ (k ∈ restrictKeys d ks ↔ k ∈ d ∧ k ∈ ks) := by
  simp

-- `collectAllVars` collects exactly the variables the problem mentions.
example (objs : List ObjectiveFunction) (constraints : List PolyConstraint) (v : Var) :
    v ∈ collectAllVars objs constraints ↔ Mentions objs constraints v := by
  simp [collectAllVars, Mentions]

-- A result map (`unapplyTransformToVarMap`, `postprocess`).
example (m : VarLitMap) (ks : TreeSet Var) (k v : Var) (c : SimplexNum) (hv : v ∈ ks) (hk : k ≠ v) :
    assignmentOf (restrictKeys ((m.erase k).insert k c) ks) v = assignmentOf m v := by
  simp [hv, hk]

example (expr : VarLitMapSum) (m : VarLitMap) (k : Var) (c : SimplexNum) :
    evalLinear expr (assignmentOf (m.insert k c))
      = evalLinear expr (assignmentOf m) + coeff expr k * (c - assignmentOf m k) := by
  rw [assignmentOf_insert_eq_update, evalLinear_update]

/-! ## The solver's own edits, from the `insert`/`erase`/`coeff` lemmas alone -/

theorem evalLinear_shiftVarInMap_fresh (old new : Var) (shift : SimplexNum) (m : VarLitMapSum)
    (x : Assignment) (hne : old ≠ new) (hnew : new ∉ m) :
    evalLinear (shiftVarInMap old new shift m).1 x
      = evalLinear m x + coeff m old * (x new - x old) ∧
    (shiftVarInMap old new shift m).2 = coeff m old * shift := by
  unfold shiftVarInMap
  split
  · rename_i hc
    simp only [coeff_of_getElem?_eq_none hc]
    constructor <;> grind
  · rename_i c hc
    simp only [evalLinear_insert, evalLinear_erase, coeff_erase, coeff_of_getElem?_eq_some hc,
      coeff_of_not_mem hnew, hne, ↓reduceIte]
    constructor <;> grind

theorem evalLinear_splitVarInMap_fresh (old pos neg : Var) (m : VarLitMapSum) (x : Assignment)
    (h1 : old ≠ pos) (h2 : old ≠ neg) (h3 : pos ≠ neg) (hpos : pos ∉ m) (hneg : neg ∉ m) :
    evalLinear (splitVarInMap old pos neg m) x
      = evalLinear m x + coeff m old * (x pos - x neg - x old) := by
  unfold splitVarInMap
  split
  · rename_i hc
    simp only [coeff_of_getElem?_eq_none hc]
    grind
  · rename_i c hc
    simp only [evalLinear_insert, evalLinear_erase, coeff_insert, coeff_erase,
      coeff_of_getElem?_eq_some hc, coeff_of_not_mem hpos, coeff_of_not_mem hneg, h1, h2, h3.symm,
      ↓reduceIte]
    grind

/-- `computeObjective` is `evalLinear` at `assignmentOf`. -/
example (obj : ObjectiveFunction) (varVals : VarLitMap) :
    computeObjective obj varVals = evalLinear obj.objective (assignmentOf varVals) := by
  rw [computeObjective, evalLinear_eq_sum]; rfl

/-- No entering variable in `simplexPivot` means optimality. -/
example (expr : VarLitMapSum) (h : (expr.filter (fun _ c => c > 0)).minKey? = none) (v : Var) :
    coeff expr v ≤ 0 := by
  cases hc : expr[v]? with
  | none => rw [coeff_of_getElem?_eq_none hc]; exact Rat.le_refl
  | some c =>
    rw [coeff_of_getElem?_eq_some hc]
    have := minKey?_filter_eq_none expr _ h v c hc
    simpa [Rat.not_lt] using this

/-- The order of `simplexPivot.ratioTest`: the chosen ratio is the smallest. -/
example (l : List (SimplexNum × Var)) (m : SimplexNum × Var)
    (h : minimumBy (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)) l = some m) :
    ∀ y ∈ l, m.1 ≤ y.1 := by
  intro y hy
  have hlt := minimumBy_not_lt _ (fun a => by simp [Rat.lt_irrefl])
    (fun a b c h1 h2 => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
      grind) l m h y hy
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hlt
  exact Rat.not_lt.mp hlt.1

/-- A successful `mapAccumLM`, by induction with the inversion lemmas. -/
example (f : Nat → Nat → Except String (Nat × Nat)) (hf : ∀ s x s' y, f s x = .ok (s', y) → s ≤ s')
    (s s' : Nat) (xs ys : List Nat) (h : mapAccumLM f s xs = .ok (s', ys)) : s ≤ s' := by
  induction xs generalizing s ys with
  | nil =>
    obtain ⟨rfl, -⟩ := (mapAccumLM_nil_eq_ok f s s' ys).mp h
    exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨t, y, ys', hstep, hrest, -⟩ := (mapAccumLM_cons_eq_ok f s s' x xs ys).mp h
    exact Nat.le_trans (hf s x t y hstep) (ih t ys' hrest)

/-! ## Why the hypotheses are there -/

/-- `coeff_map` needs `f 0 = 0`: with `f c = c + 1` and `expr = ∅` it fails. -/
example : coeff ((∅ : VarLitMapSum).map (fun _ c => c + 1)) 0 ≠ (fun c => c + 1) (coeff ∅ 0) := by
  have h : (0 : SimplexNum) ≠ 0 + 1 := by grind
  rw [coeff_map' _ (fun c => c + 1)]
  simpa [coeff_empty] using h

/-- `minimumBy_not_lt` needs transitivity: a three-cycle. -/
def cyc : Fin 3 → Fin 3 → Bool := fun a b => (a, b) ∈ [((1 : Fin 3), (0 : Fin 3)), (2, 1), (0, 2)]

example : (∀ a, cyc a a = false) ∧ minimumBy cyc [0, 1, 2] = some 2 ∧ cyc 0 2 = true := by decide

/-- `minimumBy_not_lt` needs irreflexivity. -/
example : minimumBy (fun (_ _ : Nat) => true) [0, 1] = some 1
    ∧ (fun (_ _ : Nat) => true) 1 1 = true := by decide

/-- A key with coefficient 0 is still a key: the converse of `mem_of_coeff_ne_zero` fails. -/
example : (5 : Var) ∈ (∅ : VarLitMapSum).insert 5 0 ∧ coeff ((∅ : VarLitMapSum).insert 5 0) 5 = 0 := by
  simp

end UsageCheck
