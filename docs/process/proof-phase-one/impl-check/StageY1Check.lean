import Linear

/-!
Stage Y1 check (commit 5, `Proofs/PhaseOneRows.lean`): each statement of A1, A2
and A3 as `scratch/All.lean` has it (`:1089-1350`, and `:1690` for
`WellShaped.holds_iff`), closed by the library theorem, and the axioms of every
theorem of the file.

    nix develop -c lake env lean docs/process/proof-phase-one/impl-check/StageY1Check.lean

Expected: no errors, and every axioms line within
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Linear.Simplex
open Std

-- The definitions, by `rfl` against the scratch bodies.
example (c : PolyConstraint) (e : Option Var × PolyConstraint) :
    IsStd c e = ∃ k, e = (runPhaseOne.systemInStandardForm.toStandardEquation k c).2 := rfl
example (e : Option Var × PolyConstraint) :
    WellShaped e
      = (e.2 = .eq e.2.lhs e.2.rhs ∧ ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0) := rfl
example (r : SimplexNum) : artCoeff r = if r ≥ 0 then 1 else -1 := rfl
example (m m' : Var) (e : Option Var × PolyConstraint) (t : Var × Option Var × TableauRow) :
    IsRow m m' e t
      = (WellShaped e ∧ runPhaseOne.systemWithArtificialVars.toTableauRow m e = .ok (m', t)) := rfl
example (b : Var) (row : TableauRow) :
    dictRow b row
      = { varMapSum := (row.lhs.erase b).map (fun _ c => (-c) / ((row.lhs[b]?).getD 1))
          constant := row.rhs / ((row.lhs[b]?).getD 1) } := rfl

-- A1
example (k : Var) (c : PolyConstraint) :
    (∃ v r, c = .eq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c = (k, (none, .eq v r))) ∨
    (∃ v r, c = .leq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) 1) r))) ∨
    (∃ v r, c = .geq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) (-1)) r))) :=
  toStandardEquation_cases k c
example (k : Var) (c : PolyConstraint) :
    k ≤ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 ∧
      ∀ s, (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some s →
        s = k + 1 ∧ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 = k + 1 :=
  toStandardEquation_state k c
example {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    e.2 = .eq e.2.lhs e.2.rhs ∧ (∀ w, w ∈ e.2.lhs → w ∈ c.lhs ∨ e.1 = some w) ∧
      ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0 := h.shape
example {c : PolyConstraint} {e : Option Var × PolyConstraint}
    (h : IsStd c e) {x : Assignment} (he : e.2.Holds x)
    (hs : ∀ s, e.1 = some s → s ∉ c.lhs ∧ 0 ≤ x s) : c.Holds x := h.holds_of_holds he hs
example (k : Var) (c : PolyConstraint) {y : Assignment}
    (hc : c.Holds y) (hfresh : k + 1 ∉ c.lhs) :
    ∃ t, 0 ≤ t ∧
      (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.2.Holds
        (fun w => if (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some w
          then t else y w) := toStandardEquation_holds k c hc hfresh

-- A2
example {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    WellShaped e := h.wellShaped
example {e : Option Var × PolyConstraint} (h : WellShaped e)
    (x : Assignment) : e.2.Holds x ↔ evalLinear e.2.lhs x = e.2.rhs := h.holds_iff x
example (m : Var) {e : Option Var × PolyConstraint} (he : WellShaped e) :
    (∃ b κ, e.1 = some b ∧ e.2.lhs[b]? = some κ ∧ κ ≠ 0 ∧
        ¬(e.2.rhs ≠ 0 ∧ signum κ ≠ signum e.2.rhs) ∧
        runPhaseOne.systemWithArtificialVars.toTableauRow m e
          = .ok (m, (b, none, { lhs := e.2.lhs, rhs := e.2.rhs }))) ∨
      runPhaseOne.systemWithArtificialVars.toTableauRow m e
        = .ok (m + 1, (m + 1, some (m + 1),
            { lhs := e.2.lhs.insert (m + 1) (artCoeff e.2.rhs), rhs := e.2.rhs })) :=
  toTableauRow_cases m he
example {m m' : Var} {e : Option Var × PolyConstraint}
    {t : Var × Option Var × TableauRow} (h : IsRow m m' e t) :
    m ≤ m' ∧ t.2.2.rhs = e.2.rhs ∧
      (∃ β, t.2.2.lhs[t.1]? = some β ∧ β ≠ 0 ∧ 0 ≤ t.2.2.rhs / β) ∧
      (∀ w, w ∈ t.2.2.lhs → w ∈ e.2.lhs ∨ t.2.1 = some w) ∧
      (∀ a, t.2.1 = some a → t.1 = a ∧ a = m + 1 ∧ m' = m + 1) ∧
      (t.2.1 = none → e.1 = some t.1) ∧
      (∀ x : Assignment, (∀ a, t.2.1 = some a → x a = 0) →
        (evalLinear t.2.2.lhs x = t.2.2.rhs ↔ evalLinear e.2.lhs x = e.2.rhs)) := h.facts

-- A3
example (t : Tableau) (b : Var) :
    (tableauInDictionaryForm t)[b]? = t[b]?.map (dictRow b) :=
  getElem?_tableauInDictionaryForm t b
example {b : Var} {row : TableauRow} {β : SimplexNum}
    (hβ : row.lhs[b]? = some β) (hβ0 : β ≠ 0) (x : Assignment) :
    x b = (dictRow b row).value x ↔ evalLinear row.lhs x = row.rhs := value_dictRow_iff hβ hβ0 x
example {b w : Var} {row : TableauRow} (h : w = b ∨ w ∉ row.lhs) :
    coeff (dictRow b row).varMapSum w = 0 := coeff_dictRow_eq_zero h

-- Added, not in the plan.
example (v : VarLitMapSum) (s : Var) (κ t : SimplexNum) (y : Assignment) (hs : s ∉ v) :
    evalLinear (v.insert s κ) (fun w => if some s = some w then t else y w)
      = evalLinear v y + κ * t := evalLinear_insert_slack v s κ t y hs
example (r : SimplexNum) : artCoeff r ≠ 0 := artCoeff_ne_zero r
example (r : SimplexNum) : 0 ≤ r / artCoeff r := div_artCoeff_nonneg r
example {b : Var} {row : TableauRow} {β : SimplexNum} (hβ : row.lhs[b]? = some β)
    (x : Assignment) :
    (dictRow b row).value x = (row.rhs - (evalLinear row.lhs x - β * x b)) / β :=
  value_dictRow hβ x

end Linear.Simplex

#print axioms Linear.Simplex.toStandardEquation_cases
#print axioms Linear.Simplex.toStandardEquation_state
#print axioms Linear.Simplex.IsStd.shape
#print axioms Linear.Simplex.IsStd.holds_of_holds
#print axioms Linear.Simplex.evalLinear_insert_slack
#print axioms Linear.Simplex.toStandardEquation_holds
#print axioms Linear.Simplex.IsStd.wellShaped
#print axioms Linear.Simplex.WellShaped.holds_iff
#print axioms Linear.Simplex.artCoeff_ne_zero
#print axioms Linear.Simplex.div_artCoeff_nonneg
#print axioms Linear.Simplex.toTableauRow_cases
#print axioms Linear.Simplex.IsRow.facts
#print axioms Linear.Simplex.getElem?_tableauInDictionaryForm
#print axioms Linear.Simplex.value_dictRow
#print axioms Linear.Simplex.value_dictRow_iff
#print axioms Linear.Simplex.coeff_dictRow_eq_zero
