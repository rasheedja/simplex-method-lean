import Linear.Simplex.SpecSanity
import Linear.Simplex.Util
import Linear.Simplex.Solver.TwoPhase

/-!
Plan reviewer scratch (round 1): every `coeff`/`evalLinear` statement of the
plan, proved or corrected, plus the solver shapes of `TwoPhase.lean` that the
plan does not list. Self-contained (the spine of `Master.lean` is repeated in a
stronger form, see `evalLinear_eq_sum_range`).

    nix develop -c lake env lean docs/process/proof-linear-expr/scratch/Edits.lean
-/

open Linear.Simplex Linear.Simplex.SpecSanity Std

namespace Scratch

def coeff (expr : VarLitMapSum) (var : Var) : SimplexNum := expr.getD var 0

/-! ## Sums of rationals over a list (core has none of these for `Rat`) -/

theorem sum_map_add {α} (l : List α) (f g : α → SimplexNum) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem sum_map_mul_left {α} (l : List α) (k : SimplexNum) (f : α → SimplexNum) :
    (l.map (fun a => k * f a)).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem sum_map_eq_zero {α} (l : List α) (f : α → SimplexNum) (h : ∀ v ∈ l, f v = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), ih (fun v hv => h v (by simp [hv]))]
    exact Rat.add_zero _

theorem sum_map_single (l : List Var) (hnd : l.Nodup) (w : Var) (hw : w ∈ l) (c : SimplexNum) :
    (l.map (fun v => if v = w then c else 0)).sum = c := by
  induction l with
  | nil => simp at hw
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a = w
    · subst ha
      rw [sum_map_eq_zero l _ (fun v hv => by
        have : v ≠ a := fun e => hnd.1 (e ▸ hv)
        simp [this])]
      simp; grind
    · have hw' : w ∈ l := by
        rcases List.mem_cons.mp hw with h | h
        · exact absurd h.symm ha
        · exact h
      rw [ih hnd.2 hw']
      simp [ha]; grind

/-! ## The spine: a sum over `List.range n` -/

theorem evalLinear_eq_sum_keys (expr : VarLitMapSum) (x : Assignment) :
    evalLinear expr x = (expr.keys.map (fun v => coeff expr v * x v)).sum := by
  rw [evalLinear_eq_sum, ← TreeMap.map_fst_toList_eq_keys, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h : expr[p.1]? = some p.2 := TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
  simp [coeff, TreeMap.getD_eq_getD_getElem?, h]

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

/-- A number above every key. -/
def bound (expr : VarLitMapSum) : Nat := expr.keys.foldl max 0 + 1

theorem lt_bound (expr : VarLitMapSum) (k : Var) (h : k ∈ expr) : k < bound expr :=
  Nat.lt_succ_of_le (le_foldl_max_of_mem _ k 0 (TreeMap.mem_keys.mpr h))

/-- The working form of the spine: `evalLinear` is a sum of `coeff * x` over
`0, …, n-1` for any `n` at or above `bound expr`. -/
theorem evalLinear_eq_sum_range (expr : VarLitMapSum) (x : Assignment) (n : Nat)
    (hn : bound expr ≤ n) :
    evalLinear expr x = ((List.range n).map (fun v => coeff expr v * x v)).sum := by
  rw [evalLinear_eq_sum_keys]
  symm
  apply sum_map_eq_of_nodup_of_subset _ _ _ TreeMap.nodup_keys List.nodup_range
  · intro k hk
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (lt_bound expr k (TreeMap.mem_keys.mp hk)) hn)
  · intro v _ hnot
    have : v ∉ expr := fun h => hnot (TreeMap.mem_keys.mpr h)
    simp [coeff, TreeMap.getD_eq_fallback this, Rat.zero_mul]

/-! ## Coefficientwise lemmas: the master lemma and its three siblings -/

/-- The plan's master lemma. -/
theorem evalLinear_congr_coeff (a b : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff a var = coeff b var) : evalLinear a x = evalLinear b x := by
  rw [evalLinear_eq_sum_range a x (bound a + bound b) (Nat.le_add_right ..),
    evalLinear_eq_sum_range b x (bound a + bound b) (Nat.le_add_left ..)]
  simp only [h]

theorem evalLinear_add_of_coeff (a b c : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff c var = coeff a var + coeff b var) :
    evalLinear c x = evalLinear a x + evalLinear b x := by
  rw [evalLinear_eq_sum_range a x (bound a + bound b + bound c) (by omega),
    evalLinear_eq_sum_range b x (bound a + bound b + bound c) (by omega),
    evalLinear_eq_sum_range c x (bound a + bound b + bound c) (by omega), ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [h v, Rat.add_mul]

theorem evalLinear_mul_of_coeff (a b : VarLitMapSum) (k : SimplexNum) (x : Assignment)
    (h : ∀ var, coeff b var = k * coeff a var) : evalLinear b x = k * evalLinear a x := by
  rw [evalLinear_eq_sum_range a x (bound a + bound b) (Nat.le_add_right ..),
    evalLinear_eq_sum_range b x (bound a + bound b) (Nat.le_add_left ..), ← sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [h v, Rat.mul_assoc]

theorem evalLinear_single_of_coeff (a : VarLitMapSum) (w : Var) (c : SimplexNum) (x : Assignment)
    (h : ∀ var, coeff a var = if var = w then c else 0) : evalLinear a x = c * x w := by
  rw [evalLinear_eq_sum_range a x (bound a + (w + 1)) (Nat.le_add_right ..)]
  have : (fun v => coeff a v * x v) = (fun v => if v = w then c * x w else 0) := by
    funext v
    rw [h v]
    by_cases hv : v = w
    · simp [hv]
    · simp [hv, Rat.zero_mul]
  rw [this]
  exact sum_map_single _ List.nodup_range w (List.mem_range.mpr (by omega)) _

/-! ## `coeff` of each edit (plan, item 1) -/

theorem coeff_eq_getElem?_getD (expr : VarLitMapSum) (v : Var) : coeff expr v = expr[v]?.getD 0 :=
  TreeMap.getD_eq_getD_getElem?

theorem coeff_of_getElem?_eq_some {expr : VarLitMapSum} {v : Var} {c : SimplexNum}
    (h : expr[v]? = some c) : coeff expr v = c := by
  simp [coeff_eq_getElem?_getD, h]

theorem coeff_of_getElem?_eq_none {expr : VarLitMapSum} {v : Var}
    (h : expr[v]? = none) : coeff expr v = 0 := by
  simp [coeff_eq_getElem?_getD, h]

theorem coeff_of_not_mem {expr : VarLitMapSum} {v : Var} (h : v ∉ expr) : coeff expr v = 0 :=
  TreeMap.getD_eq_fallback h

theorem coeff_empty (v : Var) : coeff ∅ v = 0 := TreeMap.getD_emptyc

theorem coeff_insert (expr : VarLitMapSum) (k v : Var) (c : SimplexNum) :
    coeff (expr.insert k c) v = if k = v then c else coeff expr v := by
  simp [coeff, TreeMap.getD_insert]

theorem coeff_erase (expr : VarLitMapSum) (k v : Var) :
    coeff (expr.erase k) v = if k = v then 0 else coeff expr v := by
  simp [coeff, TreeMap.getD_erase]

/-- With `f 0 = 0`. -/
theorem coeff_map (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (hf : f 0 = 0) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = f (coeff expr v) := by
  simp only [coeff_eq_getElem?_getD, TreeMap.getElem?_map]
  cases expr[v]? <;> simp [hf]

/-- Without `f 0 = 0` the statement needs the membership test: with `f c = c + 1`
and `expr = ∅` the left side is 0 and `f (coeff expr v)` is 1. -/
theorem coeff_map' (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = if v ∈ expr then f (coeff expr v) else 0 := by
  simp only [coeff_eq_getElem?_getD, TreeMap.getElem?_map, TreeMap.mem_iff_isSome_getElem?]
  cases expr[v]? <;> simp

example : coeff ((∅ : VarLitMapSum).map (fun _ c => c + 1)) 0 ≠ (fun c => c + 1) (coeff ∅ 0) := by
  have h : (0 : SimplexNum) ≠ 0 + 1 := by grind
  rw [coeff_map' _ (fun c => c + 1)]
  simpa [coeff_empty] using h

theorem coeff_filter (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (v : Var) :
    coeff (expr.filter p) v = if p v (coeff expr v) then coeff expr v else 0 := by
  simp only [coeff_eq_getElem?_getD, TreeMap.getElem?_filter']
  cases h : expr[v]? with
  | none => simp
  | some c => by_cases hp : p v c <;> simp [Option.filter, hp]

theorem coeff_alter (expr : VarLitMapSum) (k v : Var) (f : Option SimplexNum → Option SimplexNum) :
    coeff (expr.alter k f) v = if k = v then (f expr[k]?).getD 0 else coeff expr v := by
  simp [coeff, TreeMap.getD_alter]

theorem coeff_insertWith_add (expr : VarLitMapSum) (k v : Var) (c : SimplexNum) :
    coeff (insertWith (· + ·) k c expr) v = coeff expr v + if k = v then c else 0 := by
  simp only [insertWith, coeff_alter]
  by_cases h : k = v
  · subst h
    simp only [↓reduceIte, coeff_eq_getElem?_getD]
    cases expr[k]? <;> simp <;> grind
  · simp [h]; grind

theorem coeff_withoutKeys (expr : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (withoutKeys expr ks) v = if v ∈ ks then 0 else coeff expr v := by
  simp only [withoutKeys, coeff_filter, TreeSet.mem_iff_contains]
  cases ks.contains v <;> simp

theorem coeff_restrictKeys (expr : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (restrictKeys expr ks) v = if v ∈ ks then coeff expr v else 0 := by
  simp only [restrictKeys, coeff_filter, TreeSet.mem_iff_contains]

/-! `combineVarLitMapSums`: lookup lifted from `port-algorithm/review-scratch/Prove.lean`. -/

theorem getElem?_foldl_alter (l : List (Var × SimplexNum)) (a : VarLitMap) (k : Var)
    (hd : l.Pairwise (fun p q => ¬ compare p.1 q.1 = .eq)) :
    (l.foldl
        (fun acc p => acc.alter p.1 (fun | none => some p.2 | some old => some (old + p.2))) a)[k]?
      = match a[k]?, l.find? (compare ·.1 k == .eq) with
        | x, none => x
        | none, some p => some p.2
        | some x, some p => some (x + p.2) := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.foldl_cons, ih _ hd.2, TreeMap.getElem?_alter, List.find?_cons]
    by_cases h : compare p.1 k = .eq
    · have hk : p.1 = k := by simpa using h
      have hnone : l.find? (compare ·.1 k == .eq) = none := by
        rw [List.find?_eq_none]
        intro q hq
        have h2 : p.1 ≠ q.1 := by simpa using hd.1 q hq
        have h3 : q.1 ≠ k := fun e => h2 (hk.trans e.symm)
        simpa using h3
      simp only [h, hnone, ↓reduceIte]
      subst hk
      cases a[p.1]? <;> rfl
    · have hb : (compare p.1 k == .eq) = false := by simp [h]
      simp only [h, hb, ↓reduceIte]

theorem getElem?_combineVarLitMapSums (a b : VarLitMapSum) (k : Var) :
    (combineVarLitMapSums a b)[k]?
      = match a[k]?, b[k]? with
        | x, none => x
        | none, some y => some y
        | some x, some y => some (x + y) := by
  rw [combineVarLitMapSums, TreeMap.foldl_eq_foldl_toList]
  refine (getElem?_foldl_alter _ _ _ TreeMap.distinct_keys_toList).trans ?_
  cases hb : b[k]? with
  | none =>
    have : b.toList.find? (compare ·.1 k == .eq) = none := by
      rw [TreeMap.find?_toList_eq_none_iff_not_mem, TreeMap.mem_iff_isSome_getElem?, hb]; simp
    rw [this]
  | some y =>
    have : b.toList.find? (compare ·.1 k == .eq) = some (k, y) := by
      rw [TreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some]
      refine ⟨?_, hb⟩
      have hk : k ∈ b := by rw [TreeMap.mem_iff_isSome_getElem?, hb]; rfl
      simp [TreeMap.getKey?_eq_some_iff, hk]
    rw [this]
    cases a[k]? <;> rfl

theorem coeff_combineVarLitMapSums (a b : VarLitMapSum) (v : Var) :
    coeff (combineVarLitMapSums a b) v = coeff a v + coeff b v := by
  simp only [coeff_eq_getElem?_getD, getElem?_combineVarLitMapSums]
  cases a[v]? <;> cases b[v]? <;> simp <;> try grind

theorem mem_combineVarLitMapSums (a b : VarLitMapSum) (k : Var) :
    k ∈ combineVarLitMapSums a b ↔ k ∈ a ∨ k ∈ b := by
  simp only [TreeMap.mem_iff_isSome_getElem?, getElem?_combineVarLitMapSums]
  cases a[k]? <;> cases b[k]? <;> simp

theorem mem_foldVarLitMap (ms : List VarLitMap) (k : Var) :
    k ∈ foldVarLitMap ms ↔ ∃ m ∈ ms, k ∈ m := by
  have key : ∀ (init : VarLitMap),
      k ∈ ms.foldl combineVarLitMapSums init ↔ k ∈ init ∨ ∃ m ∈ ms, k ∈ m := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
      intro init
      rw [List.foldl_cons, ih, mem_combineVarLitMapSums]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  simpa [foldVarLitMap] using key ∅

theorem coeff_foldl_combine (ms : List VarLitMap) (init : VarLitMap) (v : Var) :
    coeff (ms.foldl combineVarLitMapSums init) v = coeff init v + (ms.map (coeff · v)).sum := by
  induction ms generalizing init with
  | nil => simp; grind
  | cons m ms ih => simp only [List.foldl_cons, ih, coeff_combineVarLitMapSums, List.map_cons,
      List.sum_cons]; grind

theorem coeff_foldVarLitMap (ms : List VarLitMap) (v : Var) :
    coeff (foldVarLitMap ms) v = (ms.map (coeff · v)).sum := by
  rw [foldVarLitMap, coeff_foldl_combine, coeff_empty]; grind

/-! ## Value under edits (plan, items 2 and 3) -/

theorem evalLinear_emptyc (x : Assignment) : evalLinear ∅ x = 0 := evalLinear_empty _ (by rfl) x

theorem evalLinear_singleton (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear ((∅ : VarLitMapSum).insert v c) x = c * x v :=
  evalLinear_single_of_coeff _ v c x (fun u => by
    rw [coeff_insert, coeff_empty]; by_cases h : v = u <;> simp [h, eq_comm])

theorem evalLinear_insert' (expr : VarLitMapSum) (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear (expr.insert v c) x = evalLinear expr x + (c - coeff expr v) * x v := by
  rw [← evalLinear_singleton v (c - coeff expr v) x]
  apply evalLinear_add_of_coeff
  intro u
  rw [coeff_insert, coeff_insert, coeff_empty]
  by_cases h : v = u
  · subst h; simp; grind
  · simp [h]; grind

theorem evalLinear_erase (expr : VarLitMapSum) (v : Var) (x : Assignment) :
    evalLinear (expr.erase v) x = evalLinear expr x - coeff expr v * x v := by
  have : evalLinear expr x = evalLinear (expr.erase v) x
      + evalLinear ((∅ : VarLitMapSum).insert v (coeff expr v)) x := by
    apply evalLinear_add_of_coeff
    intro u
    rw [coeff_erase, coeff_insert, coeff_empty]
    by_cases h : v = u
    · subst h; simp; grind
    · simp [h]; grind
  rw [this, evalLinear_singleton]; grind

/-- The general `map` lemma: any `f` that is multiplication by `k`. -/
theorem evalLinear_map_of_linear (expr : VarLitMapSum) (f : SimplexNum → SimplexNum)
    (k : SimplexNum) (hf : ∀ c, f c = k * c) (x : Assignment) :
    evalLinear (expr.map (fun _ c => f c)) x = k * evalLinear expr x := by
  apply evalLinear_mul_of_coeff
  intro v
  rw [coeff_map _ _ (by rw [hf]; grind), hf]

theorem evalLinear_map_mul_left (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = k * evalLinear expr x :=
  evalLinear_map_of_linear expr _ k (fun _ => rfl) x

theorem evalLinear_map_mul_right (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c * k)) x = evalLinear expr x * k := by
  rw [evalLinear_map_of_linear expr _ k (fun c => by grind) x]; grind

/-- No `k ≠ 0` hypothesis: in Lean `c / 0 = 0`, on both sides. -/
theorem evalLinear_map_div (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c / k)) x = evalLinear expr x / k := by
  rw [evalLinear_map_of_linear expr _ k⁻¹ (fun c => by rw [Rat.div_def, Rat.mul_comm]) x,
    Rat.div_def, Rat.mul_comm]

theorem evalLinear_map_neg (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => -c)) x = -evalLinear expr x := by
  rw [evalLinear_map_of_linear expr _ (-1) (fun c => by grind) x]; grind

theorem evalLinear_map_neg_div (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => (-c) / k)) x = -evalLinear expr x / k := by
  rw [evalLinear_map_of_linear expr _ (-k⁻¹) (fun c => by rw [Rat.div_def]; grind) x,
    Rat.div_def]; grind

theorem evalLinear_combineVarLitMapSums (a b : VarLitMapSum) (x : Assignment) :
    evalLinear (combineVarLitMapSums a b) x = evalLinear a x + evalLinear b x :=
  evalLinear_add_of_coeff a b _ x (coeff_combineVarLitMapSums a b)

theorem evalLinear_foldl_combine (ms : List VarLitMap) (init : VarLitMap) (x : Assignment) :
    evalLinear (ms.foldl combineVarLitMapSums init) x
      = evalLinear init x + (ms.map (evalLinear · x)).sum := by
  induction ms generalizing init with
  | nil => simp; grind
  | cons m ms ih => simp only [List.foldl_cons, ih, evalLinear_combineVarLitMapSums, List.map_cons,
      List.sum_cons]; grind

theorem evalLinear_foldVarLitMap (ms : List VarLitMap) (x : Assignment) :
    evalLinear (foldVarLitMap ms) x = (ms.map (evalLinear · x)).sum := by
  rw [foldVarLitMap, evalLinear_foldl_combine, evalLinear_emptyc]; grind

theorem evalLinear_insertWith_add (expr : VarLitMapSum) (v : Var) (c : SimplexNum)
    (x : Assignment) :
    evalLinear (insertWith (· + ·) v c expr) x = evalLinear expr x + c * x v := by
  rw [← evalLinear_singleton v c x]
  apply evalLinear_add_of_coeff
  intro u
  rw [coeff_insertWith_add, coeff_insert, coeff_empty]

-- The solver writes the function as `fun new old => new + old` (`TwoPhase.lean:420`): same term.
example (expr : VarLitMapSum) (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear (insertWith (fun new old => new + old) v c expr) x = evalLinear expr x + c * x v :=
  evalLinear_insertWith_add expr v c x

theorem evalLinear_withoutKeys_add_restrictKeys (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) :
    evalLinear expr x = evalLinear (withoutKeys expr ks) x + evalLinear (restrictKeys expr ks) x := by
  apply evalLinear_add_of_coeff
  intro v
  rw [coeff_withoutKeys, coeff_restrictKeys]
  by_cases h : v ∈ ks <;> simp [h] <;> grind

/-! ## Value under a change of assignment (plan, item 4) -/

theorem evalLinear_congr_of_coeff_ne_zero (expr : VarLitMapSum) (x y : Assignment)
    (h : ∀ v, coeff expr v ≠ 0 → x v = y v) : evalLinear expr x = evalLinear expr y := by
  rw [evalLinear_eq_sum_range expr x _ (Nat.le_refl _),
    evalLinear_eq_sum_range expr y _ (Nat.le_refl _)]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases hc : coeff expr v = 0
  · rw [hc, Rat.zero_mul, Rat.zero_mul]
  · rw [h v hc]

theorem evalLinear_withoutKeys_of_zero (expr : VarLitMapSum) (ks : TreeSet Var) (x : Assignment)
    (h : ∀ v ∈ ks, x v = 0) : evalLinear (withoutKeys expr ks) x = evalLinear expr x := by
  rw [evalLinear_eq_sum_range expr x (bound expr + bound (withoutKeys expr ks)) (by omega),
    evalLinear_eq_sum_range (withoutKeys expr ks) x (bound expr + bound (withoutKeys expr ks))
      (by omega)]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [coeff_withoutKeys]
  by_cases hv : v ∈ ks
  · simp [hv, h v hv, Rat.mul_zero]
  · simp [hv]

theorem evalLinear_withoutKeys_of_coeff_zero (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, coeff expr v = 0) :
    evalLinear (withoutKeys expr ks) x = evalLinear expr x := by
  apply evalLinear_congr_coeff
  intro v
  rw [coeff_withoutKeys]
  by_cases hv : v ∈ ks
  · simp [hv, h v hv]
  · simp [hv]

theorem evalLinear_add_smul (expr : VarLitMapSum) (x d : Assignment) (t : SimplexNum) :
    evalLinear expr (fun v => x v + t * d v) = evalLinear expr x + t * evalLinear expr d := by
  simp only [evalLinear_eq_sum, ← sum_map_mul_left, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  grind

theorem evalLinear_update (expr : VarLitMapSum) (x : Assignment) (w : Var) (a : SimplexNum) :
    evalLinear expr (fun v => if v = w then a else x v)
      = evalLinear expr x + coeff expr w * (a - x w) := by
  rw [evalLinear_eq_sum_range expr _ (bound expr + (w + 1)) (Nat.le_add_right ..),
    evalLinear_eq_sum_range expr x (bound expr + (w + 1)) (Nat.le_add_right ..)]
  have : (fun v => coeff expr v * (if v = w then a else x v))
      = (fun v => coeff expr v * x v + if v = w then coeff expr w * (a - x w) else 0) := by
    funext v
    by_cases hv : v = w
    · subst hv; simp; grind
    · simp [hv, Rat.add_zero]
  rw [this, sum_map_add, sum_map_single _ List.nodup_range w (List.mem_range.mpr (by omega))]

theorem evalLinear_update_of_not_mem (expr : VarLitMapSum) (x : Assignment) (w : Var)
    (a : SimplexNum) (hw : w ∉ expr) :
    evalLinear expr (fun v => if v = w then a else x v) = evalLinear expr x := by
  rw [evalLinear_update, coeff_of_not_mem hw]; grind

/-! ## `assignmentOf` (plan, item 5) -/

theorem assignmentOf_eq_coeff (m : VarLitMap) : assignmentOf m = coeff m := rfl

/-! ## Shapes in `TwoPhase.lean` that the plan does not list -/

/-- `phase2ObjectiveRow` (`TwoPhase.lean:431`) is a `foldr` over the objective.
This is the lemma that lets its proof avoid `toList`. -/
theorem foldr_eq_add_evalLinear {σ} (expr : VarLitMapSum) (step : Var → SimplexNum → σ → σ)
    (init : σ) (val : σ → SimplexNum) (g : Assignment)
    (hstep : ∀ v c acc, val (step v c acc) = val acc + c * g v) :
    val (expr.foldr step init) = val init + evalLinear expr g := by
  rw [TreeMap.foldr_eq_foldr_toList, evalLinear_eq_sum]
  induction expr.toList with
  | nil => simp; grind
  | cons p l ih => simp only [List.foldr_cons, hstep, ih, List.map_cons, List.sum_cons]; grind

/-- `computeObjective` (`TwoPhase.lean:453`) is `evalLinear` at `assignmentOf`. -/
theorem computeObjective_eq (obj : ObjectiveFunction) (varVals : VarLitMap) :
    computeObjective obj varVals = evalLinear obj.objective (assignmentOf varVals) := by
  rw [computeObjective, evalLinear_eq_sum]; rfl

/-- `isConstantConstraint` (`TwoPhase.lean:163`) tests `toList`. -/
theorem toList_all_eq_zero_iff (expr : VarLitMapSum) :
    expr.toList.all (fun entry => entry.2 == 0) = true ↔ ∀ v, coeff expr v = 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h v
    cases hv : expr[v]? with
    | none => exact coeff_of_getElem?_eq_none hv
    | some c =>
      rw [coeff_of_getElem?_eq_some hv]
      simpa using h (v, c) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)
  · intro h p hp
    have := TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
    have := h p.1
    rw [coeff_of_getElem?_eq_some ‹_›] at this
    simpa using this

theorem evalLinear_eq_zero_of_coeff (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v = 0) : evalLinear expr x = 0 := by
  rw [evalLinear_congr_coeff expr ∅ x (fun v => by rw [h, coeff_empty]), evalLinear_emptyc]

/-- `shiftVarInMap` (`TwoPhase.lean:499`), from the `insert` and `erase` lemmas
alone. No freshness hypothesis is needed for the general formula. -/
theorem evalLinear_shiftVarInMap (old new : Var) (shift : SimplexNum) (m : VarLitMapSum)
    (x : Assignment) (hne : old ≠ new) :
    evalLinear (shiftVarInMap old new shift m).1 x
      = evalLinear m x - coeff m old * x old + (coeff m old - coeff m new) * x new
        - (if old ∈ m then 0 else (coeff m old - coeff m new) * x new) := by
  unfold shiftVarInMap
  split
  · rename_i hc
    have hmem : old ∉ m := by rw [TreeMap.mem_iff_isSome_getElem?, hc]; simp
    simp only [coeff_of_getElem?_eq_none hc, hmem, ↓reduceIte]
    grind
  · rename_i c hc
    have hmem : old ∈ m := by rw [TreeMap.mem_iff_isSome_getElem?, hc]; rfl
    simp only [evalLinear_insert', evalLinear_erase, coeff_erase, coeff_of_getElem?_eq_some hc,
      hne, hmem, ↓reduceIte]
    grind

/-- The form the transform proof wants: fresh `new`. -/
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
    simp only [evalLinear_insert', evalLinear_erase, coeff_erase, coeff_of_getElem?_eq_some hc,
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
    simp only [evalLinear_insert', evalLinear_erase, coeff_insert, coeff_erase,
      coeff_of_getElem?_eq_some hc, coeff_of_not_mem hpos, coeff_of_not_mem hneg, h1, h2, h3.symm,
      ↓reduceIte]
    grind

/-- `pivot.pivotEnteringRow` (`TwoPhase.lean:49`): the map's function is a named
definition, not a lambda with `/` in it. -/
example (l e : Var) (row : VarLitMapSum) (ec : SimplexNum) (x : Assignment) :
    evalLinear
      (((pivot.filterOutEnteringVarTerm e row).insert l (-1)).map
        (fun _ coeff => pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff ec coeff)) x
      = (evalLinear row x - coeff row e * x e
          + (-1 - (if e = l then 0 else coeff row l)) * x l) / (-ec) := by
  simp only [pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff,
    pivot.filterOutEnteringVarTerm, evalLinear_map_div, evalLinear_insert', evalLinear_erase,
    coeff_erase]

/-- The two `filter … |>.minKey?` selections (`TwoPhase.lean:141`, `:190`). -/
theorem minKey?_filter_eq_some (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) :
    ∃ c, expr[k]? = some c ∧ p k c = true := by
  have hk : k ∈ expr.filter p := (TreeMap.minKey?_eq_some_iff_mem_and_forall.mp h).1
  rw [TreeMap.mem_iff_isSome_getElem?, TreeMap.getElem?_filter'] at hk
  cases hc : expr[k]? with
  | none => simp [hc] at hk
  | some c =>
    refine ⟨c, rfl, ?_⟩
    simpa [hc, Option.filter] using hk

theorem minKey?_filter_eq_none (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (h : (expr.filter p).minKey? = none) (k : Var) (c : SimplexNum) (hc : expr[k]? = some c) :
    p k c = false := by
  have hempty := TreeMap.minKey?_eq_none_iff.mp h
  have hk : k ∉ expr.filter p := TreeMap.isEmpty_iff_forall_not_mem.mp hempty k
  rw [TreeMap.mem_iff_isSome_getElem?, TreeMap.getElem?_filter', hc] at hk
  cases hp : p k c with
  | false => rfl
  | true => simp [Option.filter, hp] at hk

/-- What `simplexPivot` learns when no variable can enter: optimality. -/
example (expr : VarLitMapSum) (h : (expr.filter (fun _ c => c > 0)).minKey? = none) (v : Var) :
    coeff expr v ≤ 0 := by
  cases hc : expr[v]? with
  | none => rw [coeff_of_getElem?_eq_none hc]; exact Rat.le_refl
  | some c =>
    rw [coeff_of_getElem?_eq_some hc]
    have := minKey?_filter_eq_none expr _ h v c hc
    simpa [Rat.not_lt] using this

#print axioms evalLinear_congr_coeff
#print axioms evalLinear_insert'
#print axioms evalLinear_erase
#print axioms evalLinear_map_neg_div
#print axioms evalLinear_foldVarLitMap
#print axioms evalLinear_update
#print axioms evalLinear_splitVarInMap_fresh
#print axioms foldr_eq_add_evalLinear

end Scratch
