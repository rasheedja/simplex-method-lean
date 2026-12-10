import Linear.Simplex.SpecSanity
import Linear.Simplex.Util

/-!
Plan reviewer scratch (round 1): the master lemma, by the plan's suggested route.

    nix develop -c lake env lean docs/process/proof-linear-expr/scratch/Master.lean
-/

open Linear.Simplex Linear.Simplex.SpecSanity Std

namespace Scratch

def coeff (expr : VarLitMapSum) (var : Var) : SimplexNum := expr.getD var 0

/-- `evalLinear` as a sum over the keys, written with `coeff`. -/
theorem evalLinear_eq_sum_keys (expr : VarLitMapSum) (x : Assignment) :
    evalLinear expr x = (expr.keys.map (fun v => coeff expr v * x v)).sum := by
  rw [evalLinear_eq_sum, ← TreeMap.map_fst_toList_eq_keys, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h : expr[p.1]? = some p.2 := TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
  simp [coeff, TreeMap.getD_eq_getD_getElem?, h]

theorem sum_map_eq_zero (l : List Var) (f : Var → SimplexNum) (h : ∀ v ∈ l, f v = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), ih (fun v hv => h v (by simp [hv]))]
    exact Rat.add_zero _

/-- Summing over any duplicate-free list that covers the keys gives the same
value: the extra variables have coefficient 0. -/
theorem sum_map_eq_of_nodup_of_subset (keys vars : List Var) (f : Var → SimplexNum)
    (hk : keys.Nodup) (hv : vars.Nodup) (hsub : ∀ k ∈ keys, k ∈ vars)
    (hz : ∀ v ∈ vars, v ∉ keys → f v = 0) : (vars.map f).sum = (keys.map f).sum := by
  have hperm := (List.filter_append_perm (fun v => decide (v ∈ keys)) vars).map f
  rw [← perm_sum_eq hperm, List.map_append, List.sum_append]
  have hzero : ((vars.filter (fun v => !decide (v ∈ keys))).map f).sum = 0 := by
    apply sum_map_eq_zero
    intro v hv'
    rw [List.mem_filter] at hv'
    exact hz v hv'.1 (by simpa using hv'.2)
  have hkeys : (vars.filter (fun v => decide (v ∈ keys))).Perm keys := by
    rw [List.perm_ext_iff_of_nodup (hv.sublist List.filter_sublist) hk]
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  rw [hzero, Rat.add_zero, perm_sum_eq (hkeys.map f)]

/-- The plan's intermediate statement. -/
theorem evalLinear_eq_sum_of_nodup (expr : VarLitMapSum) (x : Assignment) (vars : List Var)
    (hv : vars.Nodup) (hsub : ∀ k, k ∈ expr → k ∈ vars) :
    evalLinear expr x = (vars.map (fun v => coeff expr v * x v)).sum := by
  rw [evalLinear_eq_sum_keys]
  symm
  apply sum_map_eq_of_nodup_of_subset _ _ _ TreeMap.nodup_keys hv
  · intro k hk; exact hsub k (TreeMap.mem_keys.mp hk)
  · intro v _ hnot
    have : v ∉ expr := fun h => hnot (TreeMap.mem_keys.mpr h)
    simp [coeff, TreeMap.getD_eq_fallback this, Rat.zero_mul]

theorem le_foldl_max (l : List Nat) (i : Nat) : i ≤ l.foldl max i := by
  induction l generalizing i with
  | nil => exact Nat.le_refl _
  | cons b l ih => rw [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left i b) (ih _)

theorem le_foldl_max_of_mem (l : List Nat) (k init : Nat) (h : k ∈ l) : k ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right init k) (le_foldl_max l _)
    · exact ih _ h

theorem lt_of_mem_keys_foldl (l : List Var) (k : Var) (h : k ∈ l) : k < l.foldl max 0 + 1 :=
  Nat.lt_succ_of_le (le_foldl_max_of_mem l k 0 h)

/-- **The master lemma**: `evalLinear` depends only on `coeff`. `Var = Nat`, so
`List.range` of a bound above every key of both maps is a common key list. -/
theorem evalLinear_congr_coeff (a b : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff a var = coeff b var) : evalLinear a x = evalLinear b x := by
  let n := (a.keys ++ b.keys).foldl max 0 + 1
  have ha : ∀ k, k ∈ a → k ∈ List.range n := fun k hk =>
    List.mem_range.mpr (lt_of_mem_keys_foldl _ k (by simp [TreeMap.mem_keys.mpr hk]))
  have hb : ∀ k, k ∈ b → k ∈ List.range n := fun k hk =>
    List.mem_range.mpr (lt_of_mem_keys_foldl _ k (by simp [TreeMap.mem_keys.mpr hk]))
  rw [evalLinear_eq_sum_of_nodup a x _ List.nodup_range ha,
    evalLinear_eq_sum_of_nodup b x _ List.nodup_range hb]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [h v]

#print axioms evalLinear_congr_coeff

end Scratch
