import Lean
import Linear

/-!
Review round 1 (proof/simplex-pivot), items 1 to 3: the definitions are the agreed ones, every
agreed statement is in the library at least as strongly as agreed, and nothing depends on a
non-standard axiom.

    nix develop -c lake env lean docs/process/proof-simplex-pivot/review-scratch/Statements.lean

Written independently of `impl-check/Statements.lean`. Each `example` states a deliverable as
`plan.md` (Revision 2), `plan-review-round1.md` or `plan-review-round2.md` states it, with
every binder explicit, and its proof is the library theorem applied to the hypotheses. A weaker
library statement, or one with an extra hypothesis, would not typecheck.

Expected: no errors, no warnings; the `#print axioms` sample and two lines from the walk.
-/

set_option autoImplicit false

namespace ReviewStatements

open Linear.Simplex Std

/-! ## 1. The definitions (Revision 2 items 1 and 2) -/

/-- `Feasible` is a structure with exactly these two fields, in this order, and the
parameters `(z : Var) (dict : Dict)`. -/
example (z : Var) (dict : Dict) :
    Dict.Feasible z dict ↔
      dict.WellFormed ∧
        ∀ (var : Var) (row : DictValue), dict[var]? = some row → var ≠ z → 0 ≤ row.constant :=
  ⟨fun h => ⟨h.wellFormed, h.constant_nonneg⟩, fun h => Dict.Feasible.mk h.1 h.2⟩

/-- It has no field saying that `z` is basic: a dictionary with no rows is `Feasible`. -/
example (z : Var) : Dict.Feasible z ∅ where
  wellFormed := fun _ _ h => by rw [TreeMap.getElem?_emptyc] at h; cases h
  constant_nonneg := fun _ _ h => by rw [TreeMap.getElem?_emptyc] at h; cases h

example : @Dict.FeasiblePoint
    = fun (z : Var) (dict : Dict) (x : Assignment) =>
        Dict.Sat dict x ∧ ∀ var, var ≠ z → 0 ≤ x var := rfl

/-! ## 2. The library additions (Revision 2 item 6) -/

example {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := le_div_iff_mul_le hc

example {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := div_nonneg_of_pos ha hb

example {expr : VarLitMapSum} {v : Var} (h : coeff expr v ≠ 0) :
    expr[v]? = some (coeff expr v) :=
  getElem?_eq_some_coeff_of_coeff_ne_zero h

example {b s t : SimplexNum} (hb : 0 ≤ b) (ht : 0 ≤ t) (hmin : s < 0 → t ≤ b / (-s)) :
    0 ≤ b + s * t :=
  add_mul_nonneg_of_le_div hb ht hmin

example (k c bound : SimplexNum) (hc : 0 < c) : ∃ t, 0 ≤ t ∧ bound < k + c * t :=
  exists_nonneg_lt_add_mul k c bound hc

/-! ## Item 1: the ratio test (Revision 2 item 3; the tie-break as round 2 fixes it) -/

example {z e : Var} {d : Dict} {p : SimplexNum × Var} :
    p ∈ simplexPivot.ratioTest.ratios z d e ↔
      ∃ row c, d[p.2]? = some row ∧ p.2 ≠ z ∧ row.varMapSum[e]? = some c ∧ c < 0 ∧
        0 ≤ row.constant ∧ p.1 = row.constant / (-c) :=
  mem_ratios

example {z e l : Var} {d : Dict} (h : simplexPivot.ratioTest z d e = some l) :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v) :=
  ratioTest_eq_some h

/-- The plan's second bullet, fully quantified (`plan.md:50-51`). -/
example {z e : Var} {d : Dict} (h : simplexPivot.ratioTest z d e = none) :
    ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ r.constant →
      0 ≤ coeff r.varMapSum e :=
  fun _ _ hvz hv hconst => ratioTest_eq_none h hvz hv hconst

/-! ## Item 2: `Feasible` under a pivot, and one step (Revision 2 item 4; round 2, note 1) -/

example {z l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hf : Dict.Feasible z d) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hstep : 0 ≤ row.constant / (-c))
    (hrest : ∀ (v : Var) (r : DictValue), d[v]? = some r → v ≠ z → v ≠ l →
      0 ≤ r.constant + coeff r.varMapSum e * (row.constant / (-c)))
    (h : pivot l e d = .ok d') : Dict.Feasible z d' :=
  pivot_feasible hf hrow hc hstep hrest h

example {z l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hf : Dict.Feasible z d) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hzero : row.constant = 0) (h : pivot l e d = .ok d') : Dict.Feasible z d' :=
  pivot_feasible_of_constant_eq_zero hf hrow hc hzero h

/-- The four bullets of "One step" (`plan.md:55-64`). -/
example {z l e : Var} {d : Dict} {rowz : DictValue} (hf : Dict.Feasible z d)
    (hz : d[z]? = some rowz)
    (he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e)
    (hl : simplexPivot.ratioTest z d e = some l) :
    ∃ d', pivot l e d = .ok d' ∧ Dict.Feasible z d' ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      ∃ rowz', d'[z]? = some rowz' ∧ rowz.constant ≤ rowz'.constant :=
  simplexPivot_step hf hz he hl

/-! ## Item 3: the loop (three bullets; the fourth was dropped by Revision 2 item 7) -/

/-- First bullet, in the plan's form "for `d'[z]? = some rowz'`" (`plan.md:66-68`). -/
example {fuel : Nat} {z : Var} {d d' : Dict} (hf : Dict.Feasible z d)
    (h : simplexPivot fuel z d = .ok (some d')) :
    Dict.Feasible z d' ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      ∀ rowz', d'[z]? = some rowz' → ∀ v, coeff rowz'.varMapSum v ≤ 0 := by
  obtain ⟨hf', hsat, rowz', hz', hopt⟩ := simplexPivot_some hf h
  refine ⟨hf', hsat, fun rowz hz => ?_⟩
  rw [hz'] at hz
  cases hz
  exact hopt

/-- Second bullet (`plan.md:69-72`). -/
example {fuel : Nat} {z : Var} {d : Dict} (hf : Dict.Feasible z d)
    (h : simplexPivot fuel z d = .ok none) :
    ∃ d' rowz' e, Dict.Feasible z d' ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      d'[z]? = some rowz' ∧ 0 < coeff rowz'.varMapSum e ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d'[v]? = some r → 0 ≤ coeff r.varMapSum e :=
  simplexPivot_none hf h

/-! ## Item 4: what the certificates mean (Revision 2 item 5; round 2, note 2) -/

example {z : Var} {d d' : Dict} (h : ∀ x, Dict.Sat d' x ↔ Dict.Sat d x) (x : Assignment) :
    Dict.FeasiblePoint z d' x ↔ Dict.FeasiblePoint z d x :=
  Dict.feasiblePoint_congr h x

example {z : Var} {d : Dict} (hf : Dict.Feasible z d) :
    Dict.FeasiblePoint z d (Dict.extend d (fun _ => 0)) :=
  hf.feasiblePoint_extend_zero

example {z : Var} {d : Dict} {rowz : DictValue} {y : Assignment} (hwf : d.WellFormed)
    (hz : d[z]? = some rowz) (hopt : ∀ v, coeff rowz.varMapSum v ≤ 0)
    (hy : Dict.FeasiblePoint z d y) : y z ≤ rowz.constant :=
  hy.le_constant hwf hz hopt

example {z e : Var} {d : Dict} {t : SimplexNum} (hf : Dict.Feasible z d)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    (ht : 0 ≤ t) : Dict.FeasiblePoint z d (Dict.extend d (fun w => if w = e then t else 0)) :=
  hf.feasiblePoint_extend_single hray ht

example {z e : Var} {d : Dict} {rowz : DictValue} (hf : Dict.Feasible z d)
    (hz : d[z]? = some rowz) (hpos : 0 < coeff rowz.varMapSum e)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    (bound : SimplexNum) : ∃ y, Dict.FeasiblePoint z d y ∧ bound < y z :=
  hf.exists_feasiblePoint_gt hz hpos hray bound

/-! ## Item 5: the packaged results (`plan.md:90-100`, Revision 2 item 1) -/

example {fuel : Nat} {z : Var} {d d' : Dict} (hf : Dict.Feasible z d)
    (h : simplexPivot fuel z d = .ok (some d')) :
    ∃ rowz', d'[z]? = some rowz' ∧ Dict.Feasible z d' ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      Dict.FeasiblePoint z d (Dict.extend d' (fun _ => 0)) ∧
      Dict.extend d' (fun _ => 0) z = rowz'.constant ∧
      ∀ y, Dict.FeasiblePoint z d y → y z ≤ rowz'.constant :=
  simplexPivot_optimal hf h

example {fuel : Nat} {z : Var} {d : Dict} (hf : Dict.Feasible z d)
    (h : simplexPivot fuel z d = .ok none) :
    ∀ bound, ∃ y, Dict.FeasiblePoint z d y ∧ bound < y z :=
  simplexPivot_unbounded hf h

example {fuel : Nat} {z : Var} {d : Dict} {err : SolverError} (hf : Dict.Feasible z d)
    (hz : z ∈ d) (h : simplexPivot fuel z d = .error err) : err = .outOfFuel :=
  simplexPivot_error hf hz h

/-- `z ∈ d` in `simplexPivot_error` is needed, as the library says: on the empty dictionary,
which is `Feasible`, a run with fuel reports the "impossible" error. -/
example : simplexPivot 1 0 (∅ : Dict)
    = .error (.impossible "simplexPivot: objective row missing from the dictionary") := rfl

end ReviewStatements

/-! ## 3. Axioms -/

open Linear.Simplex in
#print axioms Dict.Feasible
open Linear.Simplex in
#print axioms Dict.FeasiblePoint
open Linear.Simplex in
#print axioms mem_ratios
open Linear.Simplex in
#print axioms ratioTest_eq_some
open Linear.Simplex in
#print axioms ratioTest_eq_none
open Linear.Simplex in
#print axioms pivot_feasible
open Linear.Simplex in
#print axioms simplexPivot_step
open Linear.Simplex in
#print axioms simplexPivot_some
open Linear.Simplex in
#print axioms simplexPivot_none
open Linear.Simplex in
#print axioms simplexPivot_optimal
open Linear.Simplex in
#print axioms simplexPivot_unbounded
open Linear.Simplex in
#print axioms simplexPivot_error
open Linear.Simplex in
#print axioms Dict.FeasiblePoint.le_constant
open Linear.Simplex in
#print axioms Dict.Feasible.exists_feasiblePoint_gt
open Linear.Simplex in
#print axioms le_div_iff_mul_le
open Linear.Simplex in
#print axioms getElem?_eq_some_coeff_of_coeff_ne_zero

open Lean Elab Command in
elab "#walk_touched_modules" : command => do
  let env ← getEnv
  let wanted : Array Name := #[`Linear.Simplex.Proofs.Feasible,
    `Linear.Simplex.Proofs.SimplexPivot, `Linear.Simplex.Proofs.MapLemmas,
    `Linear.Simplex.Proofs.LinearExpr]
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut others : Nat := 0
  let mut suspicious : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless wanted.contains modName do continue
    match info with
    | .thmInfo _ => theorems := theorems + 1
    | .defnInfo v =>
      others := others + 1
      if v.safety != .safe then suspicious := suspicious.push s!"{name}: not a safe definition"
    | .axiomInfo _ => suspicious := suspicious.push s!"{name}: axiom"
    | .opaqueInfo _ => suspicious := suspicious.push s!"{name}: opaque"
    | _ => others := others + 1
    let axs ← liftCoreM (collectAxioms name)
    for a in axs do
      unless standard.contains a do
        suspicious := suspicious.push s!"{name}: depends on {a}"
  logInfo m!"{theorems} theorems and {others} other constants in Feasible, SimplexPivot, \
    MapLemmas and LinearExpr"
  if suspicious.isEmpty then
    logInfo "nothing outside propext, Classical.choice, Quot.sound"
  else
    for s in suspicious do logError s

#walk_touched_modules
