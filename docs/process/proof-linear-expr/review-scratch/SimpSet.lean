import Lean
import Linear

/-!
Review round 1, item 4: the `@[simp]` set.

    nix develop -c lake env lean docs/process/proof-linear-expr/review-scratch/SimpSet.lean
-/

set_option autoImplicit false

namespace ReviewSimp

open Linear.Simplex Std

/-! ## 1. Every `@[simp]` lemma of the two modules, restated as a goal and given to bare `simp`

If another `simp` lemma rewrote a left-hand side into something its own lemma no longer
matches, or if two lemmas looped, the goal would not close.

Expected output of this file: the `#eval` report below, naming `getElem?_insertWith_self` as the
one lemma bare `simp` does not close, and no errors or warnings. Every other negative result is
recorded with `fail_if_success`. -/

open Lean Meta Elab Term Tactic in
#eval show TermElabM Unit from do
  let env ← getEnv
  let mods := [`Linear.Simplex.Proofs.MapLemmas, `Linear.Simplex.Proofs.LinearExpr]
  let simpThms ← getSimpTheorems
  let mut tested : Array Name := #[]
  let mut failed : Array (Name × String) := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless mods.contains env.header.moduleNames[idx.toNat]! do continue
    unless info matches .thmInfo _ do continue
    unless simpThms.isLemma (.decl name) do continue
    tested := tested.push name
    let type := info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => Level.zero)
    let goal ← mkFreshExprMVar type
    try
      let rest ← Lean.Elab.Term.withSynthesize <| runTactic goal.mvarId! (← `(tactic| (intros; simp)))
      unless rest.1.isEmpty do
        failed := failed.push (name, s!"{rest.1.length} goal(s) left")
    catch e =>
      failed := failed.push (name, ← e.toMessageData.toString)
  IO.println s!"simp lemmas tested: {tested.size}"
  IO.println s!"{tested.qsort (fun a b => a.toString < b.toString)}"
  IO.println s!"not closed by bare simp: {failed}"

/-! ## 2. Mixed goals -/

-- insert over erase over map: lands in one normal form, arithmetic left for `grind`.
example (expr : VarLitMapSum) (a b : Var) (c k : SimplexNum) (x : Assignment) :
    evalLinear (((expr.erase a).insert b c).map (fun _ q => k * q)) x
      = k * (evalLinear expr x - coeff expr a * x a
              + (c - if a = b then 0 else coeff expr b) * x b) := by
  simp

-- stand-ins inside stand-ins
example (a b : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (withoutKeys (combineVarLitMapSums a (restrictKeys b ks)) ks) v
      = if v ∈ ks then 0 else coeff a v + 0 := by
  simp
  grind

example (a b : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    v ∈ withoutKeys (combineVarLitMapSums a (insertWith (· + ·) 3 1 b)) ks
      ↔ (v ∈ a ∨ 3 = v ∨ v ∈ b) ∧ v ∉ ks := by
  simp

-- `evalLinear_singleton` (high) against `evalLinear_insert`
example (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear ((∅ : VarLitMapSum).insert v c) x = c * x v := by simp
-- two inserts into `∅`: singleton, then the general lemma
example (v w : Var) (c d : SimplexNum) (x : Assignment) :
    evalLinear (((∅ : VarLitMapSum).insert v c).insert w d) x
      = c * x v + (d - if v = w then c else 0) * x w := by simp

-- `mem_unions_append` / `mem_unions_map` (high) against `mem_unions`
example (l : List VarLitMapSum) (ss : List (TreeSet Var compare)) (k : Var) :
    k ∈ unions (l.map (fun m => keysSet m) ++ ss) ↔ (∃ m ∈ l, k ∈ m) ∨ ∃ s ∈ ss, k ∈ s := by simp

-- `getElem?_insertWith` on `Var`: the test becomes `k = k'`
example (f : SimplexNum → SimplexNum → SimplexNum) (k k' : Var) (c : SimplexNum) (m : VarLitMap) :
    (insertWith f k c m)[k']? = if k = k' then some (m[k]?.elim c (f c)) else m[k']? := by simp

-- FINDING: at the inserted key `simp` proves the key present (`mem_insertWith`), so core's
-- `getElem?_pos` fires before `getElem?_insertWith_self` and leaves `(insertWith f k c m)[k]`,
-- about which the library says nothing.
example (f : SimplexNum → SimplexNum → SimplexNum) (k : Var) (c : SimplexNum) (m : VarLitMap) :
    (insertWith f k c m)[k]? = some (m[k]?.elim c (f c)) := by
  fail_if_success (simp; done)
  simp [-getElem?_pos]

-- The same with `withoutKeys` / `restrictKeys` as soon as membership is given to `simp`.
set_option linter.unusedVariables false in -- `hd` is used inside `fail_if_success` only
example (d : Dict) (ks : TreeSet Var) (k : Var) (hd : k ∈ d) (hk : k ∉ ks) :
    (withoutKeys d ks)[k]? = d[k]? := by
  fail_if_success (simp [hk, hd]; done)
  rw [getElem?_withoutKeys]; simp only [hk, ↓reduceIte]
set_option linter.unusedVariables false in -- `hd` is used inside `fail_if_success` only
example (d : Dict) (ks : TreeSet Var) (k : Var) (hd : k ∈ d) (hk : k ∈ ks) :
    (restrictKeys d ks)[k]? = d[k]? := by
  fail_if_success (simp [hk, hd]; done)
  rw [getElem?_restrictKeys]; simp only [hk, ↓reduceIte]
-- `Std`'s own lookups do not have the problem, because `getElem_erase` exists.
example (d : Dict) (a k : Var) (hd : k ∈ d) (hk : a ≠ k) : (d.erase a)[k]? = d[k]? := by
  simp [hk, hd]
-- With the lookup result as the hypothesis (not membership) it goes through.
example (d : Dict) (ks : TreeSet Var) (k : Var) (row : DictValue) (hd : d[k]? = some row)
    (hk : k ∉ ks) : (withoutKeys d ks)[k]? = some row := by
  simp [hk, hd]

-- a result map
example (m : VarLitMap) (ks : TreeSet Var) (k v : Var) (c : SimplexNum) (hv : v ∈ ks) :
    assignmentOf (restrictKeys ((m.erase k).insert k c) ks) v
      = if k = v then c else assignmentOf m v := by
  simp [hv]
  grind

-- `signum` lemmas do not disturb the test of `toTableauRow`
example (c r : SimplexNum) (h : ¬(r ≠ 0 ∧ signum c ≠ signum r)) : 0 ≤ r / c := by
  simp at h
  exact div_nonneg_of_signum_eq c r (by simpa using h)

-- `mapAccumL`, `minimumBy`
example (f : Nat → Nat → Nat × Nat) (s : Nat) (xs : List Nat) :
    (mapAccumL f s xs).2.length = xs.length ∧ mapAccumL f s [] = (s, []) := by simp
example (lt : Nat → Nat → Bool) (xs : List Nat) (h : xs ≠ []) : minimumBy lt xs ≠ none := by
  simpa using h

/-! ## 3. Where `simp` rewrites a lambda before the `map` lemma can see it

`Rat.mul_one`, `Rat.one_mul`, `Rat.zero_mul`, `Rat.neg_neg` are `simp` lemmas. `simp` works on
the lambda first, and no library lemma matches `expr.map (fun _ c => c)` or
`expr.map (fun _ _ => 0)`. -/

example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c * 1)) x = evalLinear expr x := by
  fail_if_success (simp; done)
  rw [evalLinear_map_mul_right, Rat.mul_one]
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => - -c)) x = evalLinear expr x := by
  fail_if_success (simp; done)
  rw [evalLinear_map_of_linear expr _ 1 (fun c => by grind), Rat.one_mul]
example (expr : VarLitMapSum) (k : SimplexNum) (hk : k = 1) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = evalLinear expr x := by
  fail_if_success (simp [hk]; done)
  rw [evalLinear_map_mul_left, hk, Rat.one_mul]
example (expr : VarLitMapSum) (k : SimplexNum) (hk : k = 0) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = 0 := by
  fail_if_success (simp [hk]; done)
  rw [evalLinear_map_mul_left, hk, Rat.zero_mul]

/-! ## 4. What `simp` knows about `Rat` (the module doc says "no ring lemmas") -/

example (c : SimplexNum) : c * 1 = c := by simp
example (c : SimplexNum) : 1 * c = c := by simp
example (c : SimplexNum) : c * 0 = 0 := by simp
example (c : SimplexNum) : 0 * c = 0 := by simp
example (c : SimplexNum) : - -c = c := by simp
example (c : SimplexNum) : c + 0 = c := by
  fail_if_success simp
  exact Rat.add_zero c
example (c : SimplexNum) : c - 0 = c := by
  fail_if_success simp
  grind
example (c : SimplexNum) : c - c = 0 := by
  fail_if_success simp
  grind

end ReviewSimp
