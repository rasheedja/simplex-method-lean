import Lean
import Linear

/-!
Review round 2 (commit 3de7720): the lemmas proposed in `review-round1.md`, each written as
proposed and closed by the library lemma; the `simp` attributes; the goals round 1 recorded as
stuck; every `@[simp]` lemma given to bare `simp` again; axioms.

    nix develop -c lake env lean docs/process/proof-linear-expr/review-scratch/Round2.lean

Expected: no errors, no warnings; the three report lines of the two `#eval`s.
-/

set_option autoImplicit false

namespace ReviewRound2

open Linear.Simplex Std

universe u v

/-! ## Each proposed statement, as proposed -/

section
variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp]

-- Finding 1
example (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp)
    (h : k ∈ insertWith f k new m) : (insertWith f k new m)[k] = m[k]?.elim new (f new) :=
  getElem_insertWith_self f k new m h
example [LawfulEqCmp cmp] (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α)
    (h : k ∈ withoutKeys m ks) :
    (withoutKeys m ks)[k] = m[k]'((mem_withoutKeys m ks k).mp h).1 := getElem_withoutKeys m ks k h
example [LawfulEqCmp cmp] (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α)
    (h : k ∈ restrictKeys m ks) :
    (restrictKeys m ks)[k] = m[k]'((mem_restrictKeys m ks k).mp h).1 :=
  getElem_restrictKeys m ks k h

-- Finding 2
example (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum :=
  sum_map_nonneg l f h
example (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, 0 ≤ f a) :
    (l.map f).sum = 0 ↔ ∀ a ∈ l, f a = 0 := sum_map_eq_zero_iff_of_nonneg l f h
example (l : List α) (f : α → SimplexNum) : (l.map (fun a => -f a)).sum = -(l.map f).sum :=
  sum_map_neg l f
end

example (expr : VarLitMapSum) (x : Assignment) (h : ∀ v, 0 ≤ coeff expr v * x v) :
    0 ≤ evalLinear expr x := evalLinear_nonneg expr x h
example (expr : VarLitMapSum) (x : Assignment) (h : ∀ v, coeff expr v * x v ≤ 0) :
    evalLinear expr x ≤ 0 := evalLinear_nonpos expr x h

-- Finding 3
example (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (h : (expr.filter p).minKey? = none) (v : Var) (hp : p v (coeff expr v) = true) :
    coeff expr v = 0 := coeff_eq_zero_of_minKey?_filter_eq_none expr p h v hp
example (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : k ∈ expr ∧ p k (coeff expr k) = true :=
  minKey?_filter_eq_some_coeff expr p k h

-- Finding 4
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c)) x = evalLinear expr x := evalLinear_map_id expr x
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ _ => 0)) x = 0 := evalLinear_map_zero expr x

-- Finding 5
example (m : VarLitMap) (v : Var) : m.getD v 0 = assignmentOf m v := getD_zero_eq_assignmentOf m v

/-! ## The goals round 1 recorded as stuck -/

example (f : SimplexNum → SimplexNum → SimplexNum) (k : Var) (c : SimplexNum) (m : VarLitMap) :
    (insertWith f k c m)[k]? = some (m[k]?.elim c (f c)) := by simp
example (d : Dict) (ks : TreeSet Var) (k : Var) (hd : k ∈ d) (hk : k ∉ ks) :
    (withoutKeys d ks)[k]? = d[k]? := by simp [hk, hd]
example (d : Dict) (ks : TreeSet Var) (k : Var) (hd : k ∈ d) (hk : k ∈ ks) :
    (restrictKeys d ks)[k]? = d[k]? := by simp [hk, hd]
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c * 1)) x = evalLinear expr x := by simp
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => - -c)) x = evalLinear expr x := by simp
example (expr : VarLitMapSum) (k : SimplexNum) (hk : k = 1) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = evalLinear expr x := by simp [hk]
example (expr : VarLitMapSum) (k : SimplexNum) (hk : k = 0) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = 0 := by simp [hk]
example (valMap : VarLitMap) (orig pos neg v : Var) :
    assignmentOf (unapplyTransformToVarMap (.split orig pos neg) valMap) v
      = if orig = v then assignmentOf valMap pos - assignmentOf valMap neg
        else if pos = v then 0 else if neg = v then 0 else assignmentOf valMap v := by
  simp [unapplyTransformToVarMap, getD_zero_eq_assignmentOf]

-- Optimality, end to end, from the library alone.
example (expr : VarLitMapSum) (y : Assignment)
    (h : (expr.filter (fun _ coeff => coeff > 0)).minKey? = none) (hy : ∀ v, 0 ≤ y v) :
    evalLinear expr y ≤ 0 := by
  apply evalLinear_nonpos
  intro v
  have h1 := coeff_eq_zero_of_minKey?_filter_eq_none expr _ h v
  have h2 := Rat.mul_nonneg (a := -coeff expr v) (b := y v) (by grind) (hy v)
  grind

-- The `map` lemmas of round 1 still fire on the solver's lambdas with the two new ones present.
example (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = k * evalLinear expr x
      ∧ evalLinear (expr.map (fun _ c => c * k)) x = evalLinear expr x * k
      ∧ evalLinear (expr.map (fun _ c => c / k)) x = evalLinear expr x / k
      ∧ evalLinear (expr.map (fun _ c => -c)) x = -evalLinear expr x
      ∧ evalLinear (expr.map (fun _ c => (-c) / k)) x = -evalLinear expr x / k := by
  simp

end ReviewRound2

/-! ## Attributes, the `simp` set against itself, axioms -/

open Lean Meta Elab Term Tactic in
#eval show TermElabM Unit from do
  let env ← getEnv
  let mods := [`Linear.Simplex.Proofs.MapLemmas, `Linear.Simplex.Proofs.LinearExpr]
  let simpThms ← getSimpTheorems
  let expectSimp := [`Linear.Simplex.getElem_insertWith_self, `Linear.Simplex.getElem_withoutKeys,
    `Linear.Simplex.getElem_restrictKeys, `Linear.Simplex.evalLinear_map_id,
    `Linear.Simplex.evalLinear_map_zero]
  let expectNotSimp := [`Linear.Simplex.getD_zero_eq_assignmentOf, `Linear.Simplex.sum_map_neg,
    `Linear.Simplex.sum_map_nonneg, `Linear.Simplex.sum_map_eq_zero_iff_of_nonneg,
    `Linear.Simplex.evalLinear_nonneg, `Linear.Simplex.evalLinear_nonpos,
    `Linear.Simplex.minKey?_filter_eq_some_coeff,
    `Linear.Simplex.coeff_eq_zero_of_minKey?_filter_eq_none]
  let wrong := (expectSimp.filter fun n => !simpThms.isLemma (.decl n))
    ++ (expectNotSimp.filter fun n => simpThms.isLemma (.decl n))
  IO.println s!"simp attributes not as proposed: {wrong}"
  let mut tested := 0
  let mut theorems := 0
  let mut failed : Array (Name × String) := #[]
  let mut bad : Array (Name × Array Name) := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless mods.contains env.header.moduleNames[idx.toNat]! do continue
    let axs ← collectAxioms name
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      bad := bad.push (name, axs)
    unless info matches .thmInfo _ do continue
    theorems := theorems + 1
    unless simpThms.isLemma (.decl name) do continue
    tested := tested + 1
    let type := info.type.instantiateLevelParams info.levelParams
      (info.levelParams.map fun _ => Level.zero)
    let goal ← mkFreshExprMVar type
    try
      let rest ← Lean.Elab.Term.withSynthesize <|
        runTactic goal.mvarId! (← `(tactic| (intros; simp)))
      unless rest.1.isEmpty do failed := failed.push (name, s!"{rest.1.length} goal(s) left")
    catch e => failed := failed.push (name, ← e.toMessageData.toString)
  IO.println s!"{tested} simp lemmas given to bare simp; not closed: {failed}"
  IO.println s!"{theorems} theorem constants; constants with axioms beyond the three: {bad}"

/-! ## The one lemma the report above still names

`getElem?_insertWith_self` is not closed by bare `simp` when the comparator is a variable with
only `TransCmp`: `simp` takes the general `getElem?_insertWith` first and cannot decide
`cmp k k = .eq`. This is not finding 1 (that was the `Var` instance, which now closes, above) and
it touches no map of the project: with a lawful comparator, as `Var` and `ConstraintKey` have, it
closes. `simp high` on the `_self` lemma closes the abstract case too. -/

namespace ReviewRound2

open Linear.Simplex Std

universe u v

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp]

example (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    (insertWith f k new m)[k]? = some (m[k]?.elim new (f new)) := by
  fail_if_success (simp; done)
  exact getElem?_insertWith_self f k new m

example [LawfulEqCmp cmp] (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    (insertWith f k new m)[k]? = some (m[k]?.elim new (f new)) := by simp

example (f : RelationSummary → RelationSummary → RelationSummary) (k : ConstraintKey)
    (new : RelationSummary) (m : TreeMap ConstraintKey RelationSummary) :
    (insertWith f k new m)[k]? = some (m[k]?.elim new (f new)) := by simp

attribute [local simp high] getElem?_insertWith_self in
example (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    (insertWith f k new m)[k]? = some (m[k]?.elim new (f new)) := by simp

end ReviewRound2
