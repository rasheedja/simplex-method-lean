import Lean
import Linear

/-!
Review round 2 (proof/pivot), commit ad76b10: the fix round changed what it should and nothing
else.

    nix develop -c lake env lean docs/process/proof-pivot/review-scratch/Round2.lean

`Statements.lean` (round 1) still closes 50 of its 53 examples at this commit. The three that
fail apply a lemma of finding 3 with arguments that are now implicit; they are restated here,
with the same statements, as are the new and the moved lemmas.

Expected: no errors, no warnings; two lines from the walk at the end.
-/

set_option autoImplicit false

namespace ReviewRound2

open Linear.Simplex Std

/-! ## The definitions are untouched -/

example : @DictValue.value
    = fun (row : DictValue) (x : Assignment) => row.constant + evalLinear row.varMapSum x := rfl

example : @Dict.Sat
    = fun (dict : Dict) (x : Assignment) =>
        ∀ (var : Var) (row : DictValue), dict[var]? = some row → x var = row.value x := rfl

example : @Dict.WellFormed
    = fun (dict : Dict) =>
        ∀ (var : Var) (row : DictValue), dict[var]? = some row →
          ∀ basic, basic ∈ dict → coeff row.varMapSum basic = 0 := rfl

example : @Dict.extend
    = fun (dict : Dict) (y : Assignment) =>
        fun var => match dict[var]? with
          | some row => row.value y
          | none => y var := rfl

example : @Dict.WellFormedKeys
    = fun (dict : Dict) =>
        ∀ (var : Var) (row : DictValue), dict[var]? = some row →
          ∀ basic, basic ∈ dict → basic ∉ row.varMapSum := rfl

/-! ## Finding 1: the two sign lemmas, as proposed -/

example (row : DictValue) (x : Assignment) (h : ∀ v, coeff row.varMapSum v * x v ≤ 0) :
    row.value x ≤ row.constant :=
  row.value_le_constant x h

example (row : DictValue) (x : Assignment) (h : ∀ v, 0 ≤ coeff row.varMapSum v * x v) :
    row.constant ≤ row.value x :=
  row.constant_le_value x h

/-- The consumer of round 1: the optimality bound, with `DictValue.value` left folded. -/
example {z : Var} {d : Dict} {zrow : DictValue} (hwf : d.WellFormed) (hz : d[z]? = some zrow)
    (hnone : (zrow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none)
    (x : Assignment) (hx : d.Sat x) (hnn : ∀ v, v ≠ z → 0 ≤ x v) : x z ≤ zrow.constant := by
  rw [hx z zrow hz]
  apply zrow.value_le_constant
  intro v
  by_cases hvz : v = z
  · rw [hvz, hwf.coeff_self hz, Rat.zero_mul]
    exact Rat.le_refl
  · have h1 := coeff_eq_zero_of_minKey?_filter_eq_none zrow.varMapSum _ hnone v
    have h2 := Rat.mul_nonneg (a := -coeff zrow.varMapSum v) (by grind) (hnn v hvz)
    grind

/-! ## Finding 2: the two lookups, for any map -/

section

universe u v

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp]

example {m : TreeMap α β cmp} {k : α} {b : β} (h : m[k]? = some b) : k ∈ m :=
  mem_of_getElem?_eq_some h

example {m : TreeMap α β cmp} {k : α} (h : m[k]? = none) : k ∉ m :=
  not_mem_of_getElem?_eq_none h

end

/-- On a dictionary, on an expression, and on a map with another key type. -/
example {d : Dict} {v : Var} {row : DictValue} (h : d[v]? = some row) : v ∈ d :=
  mem_of_getElem?_eq_some h

example {expr : VarLitMapSum} {v : Var} (h : expr[v]? = none) : v ∉ expr :=
  not_mem_of_getElem?_eq_none h

example {m : TreeMap ConstraintKey RelationSummary} {k : ConstraintKey} {s : RelationSummary}
    (h : m[k]? = some s) : k ∈ m :=
  mem_of_getElem?_eq_some h

/-! ## Finding 3: the four lemmas, with the statements of round 1 -/

example (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment)
    (hc : row.varMapSum[e]? = some c) (hl : coeff row.varMapSum l = 0) :
    (pivot.pivotEnteringRow l e row c).value x = (x l - (row.value x - c * x e)) / c :=
  value_pivotEnteringRow_of_coeff_eq_zero x hc hl

example (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment)
    (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0) (hl : coeff row.varMapSum l = 0) :
    x l = row.value x ↔ x e = (pivot.pivotEnteringRow l e row c).value x :=
  value_pivotEnteringRow_iff x hc hc0 hl

example (e : Var) (p r : DictValue) (x : Assignment) (h : x e = p.value x) :
    (pivot.substitute e p r).value x = r.value x :=
  value_substitute_of_eq r h

example (e : Var) (p r : DictValue) (v : Var) (h : v ∈ (pivot.substitute e p r).varMapSum) :
    v ∈ p.varMapSum ∨ (v ∈ r.varMapSum ∧ v ≠ e) :=
  mem_substitute h

/-- The case the fix-round report says it did not test: a literal assignment and no expected
type. The implicit arguments are found from the hypothesis all the same. -/
example (e : Var) (p r : DictValue) (h : (0 : SimplexNum) = p.value (fun _ => 0)) :
    (pivot.substitute e p r).value (fun _ => 0) = r.value (fun _ => 0) := by
  have := value_substitute_of_eq (e := e) (x := fun _ => 0) r h
  exact this

end ReviewRound2

/-! ## Axioms: every constant of the four modules the two commits touch -/

open Lean Elab Command in
elab "#walk_touched_modules" : command => do
  let env ← getEnv
  let wanted : Array Name := #[`Linear.Simplex.Proofs.Dict, `Linear.Simplex.Proofs.Pivot,
    `Linear.Simplex.Proofs.MapLemmas, `Linear.Simplex.Proofs.LinearExpr]
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut defs : Nat := 0
  let mut others : Nat := 0
  let mut suspicious : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless wanted.contains modName do continue
    match info with
    | .thmInfo _ => theorems := theorems + 1
    | .defnInfo v =>
      defs := defs + 1
      if v.safety != .safe then suspicious := suspicious.push s!"{name}: not a safe definition"
    | .axiomInfo _ => suspicious := suspicious.push s!"{name}: axiom"
    | .opaqueInfo _ => suspicious := suspicious.push s!"{name}: opaque"
    | _ => others := others + 1
    let axs ← liftCoreM (collectAxioms name)
    for a in axs do
      unless standard.contains a do
        suspicious := suspicious.push s!"{name}: depends on {a}"
  logInfo m!"{theorems} theorems, {defs} definitions, {others} other constants in the four \
    modules under Proofs/"
  if suspicious.isEmpty then
    logInfo "nothing outside propext, Classical.choice, Quot.sound"
  else
    for s in suspicious do logError s

#walk_touched_modules
