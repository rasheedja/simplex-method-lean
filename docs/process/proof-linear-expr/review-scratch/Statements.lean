import Lean
import Linear

/-!
Review round 1, item 1 (statements) and item 2 (axioms sample).

Every deliverable of `plan.md` (with Revision 2) and of `plan-review-round1.md`
is written here **as agreed** and closed by the library lemma with `exact` or a
plain application. If the library statement were weaker, or had an extra
hypothesis, the `example` would not typecheck.

    nix develop -c lake env lean docs/process/proof-linear-expr/review-scratch/Statements.lean

Expected: no errors, no warnings; only the `#print axioms` lines at the end.
-/

set_option autoImplicit false

namespace ReviewStatements

open Linear.Simplex Std

universe u v w

/-! ## `MapLemmas.lean` -/

section MapLemmas

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering}

-- `insertWith`: the `Util` reviewer's `match` form follows from the `Option.elim` form.
example [TransCmp cmp] (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    (insertWith f k new m)[k]? = some (match m[k]? with | none => new | some old => f new old) := by
  rw [getElem?_insertWith_self]
  cases m[k]? <;> rfl

example [TransCmp cmp] (f : β → β → β) (k k' : α) (new : β) (m : TreeMap α β cmp)
    (h : cmp k k' ≠ .eq) : (insertWith f k new m)[k']? = m[k']? :=
  getElem?_insertWith_of_ne f k k' new m h

example [TransCmp cmp] (f : β → β → β) (k k' : α) (new : β) (m : TreeMap α β cmp) :
    k' ∈ insertWith f k new m ↔ cmp k k' = .eq ∨ k' ∈ m :=
  mem_insertWith f k k' new m

-- 4(h): generic in `α β cmp`, and usable on a `Dict` and on a `ConstraintKey` map.
example [TransCmp cmp] [LawfulEqCmp cmp] (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    (withoutKeys m ks)[k]? = if k ∈ ks then none else m[k]? := getElem?_withoutKeys m ks k
example [TransCmp cmp] [LawfulEqCmp cmp] (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    (restrictKeys m ks)[k]? = if k ∈ ks then m[k]? else none := getElem?_restrictKeys m ks k
example [TransCmp cmp] [LawfulEqCmp cmp] (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    k ∈ withoutKeys m ks ↔ k ∈ m ∧ k ∉ ks := mem_withoutKeys m ks k
example [TransCmp cmp] [LawfulEqCmp cmp] (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    k ∈ restrictKeys m ks ↔ k ∈ m ∧ k ∈ ks := mem_restrictKeys m ks k
example (d : Dict) (ks : TreeSet Var) (k : Var) :
    (withoutKeys d ks)[k]? = if k ∈ ks then none else d[k]? := getElem?_withoutKeys d ks k
example (d : Dict) (ks : TreeSet Var) (k : Var) :
    (restrictKeys d ks)[k]? = if k ∈ ks then d[k]? else none := getElem?_restrictKeys d ks k

example (m : TreeMap Var β) (k : Var) : k ∈ keysSet m ↔ k ∈ m := mem_keysSet m k
example (ss : List (TreeSet Var)) (k : Var) : k ∈ unions ss ↔ ∃ s ∈ ss, k ∈ s := mem_unions ss k

example (a b : VarLitMapSum) (k : Var) : k ∈ combineVarLitMapSums a b ↔ k ∈ a ∨ k ∈ b :=
  mem_combineVarLitMapSums a b k
example (ms : List VarLitMap) (k : Var) : k ∈ foldVarLitMap ms ↔ ∃ m ∈ ms, k ∈ m :=
  mem_foldVarLitMap ms k

-- "lookup is `a`'s value, `b`'s value, or their sum": the three cases, read off the lemma.
example (a b : VarLitMapSum) (k : Var) (hb : b[k]? = none) :
    (combineVarLitMapSums a b)[k]? = a[k]? := by
  rw [getElem?_combineVarLitMapSums, hb]
example (a b : VarLitMapSum) (k : Var) (y : SimplexNum) (ha : a[k]? = none) (hb : b[k]? = some y) :
    (combineVarLitMapSums a b)[k]? = some y := by
  rw [getElem?_combineVarLitMapSums, ha, hb]
example (a b : VarLitMapSum) (k : Var) (x y : SimplexNum) (ha : a[k]? = some x)
    (hb : b[k]? = some y) : (combineVarLitMapSums a b)[k]? = some (x + y) := by
  rw [getElem?_combineVarLitMapSums, ha, hb]

end MapLemmas

section Accum

variable {ε : Type u} {σ : Type v} {α : Type w} {β : Type u}

-- `mapAccumL`: the two defining equations in the form of the definition.
example (f : σ → α → σ × β) (s : σ) : mapAccumL f s [] = (s, []) := mapAccumL_nil f s
example (f : σ → α → σ × β) (s : σ) (x : α) (xs : List α) :
    mapAccumL f s (x :: xs)
      = (let (s', y) := f s x
         let (s'', ys) := mapAccumL f s' xs
         (s'', y :: ys)) := mapAccumL_cons f s x xs
example (f : σ → α → σ × β) (s : σ) (xs : List α) : (mapAccumL f s xs).2.length = xs.length :=
  length_mapAccumL f s xs
example (f : σ → α → σ × β) (s : σ) (xs ys : List α) :
    mapAccumL f s (xs ++ ys)
      = ((mapAccumL f (mapAccumL f s xs).1 ys).1,
         (mapAccumL f s xs).2 ++ (mapAccumL f (mapAccumL f s xs).1 ys).2) :=
  mapAccumL_append f s xs ys

-- `mapAccumLM`: the report states `_cons` as a nested `match`; it is the `do` block.
example (f : σ → α → Except ε (σ × β)) (s : σ) : mapAccumLM f s [] = pure (s, []) :=
  mapAccumLM_nil f s
example (f : σ → α → Except ε (σ × β)) (s : σ) (x : α) (xs : List α) :
    mapAccumLM f s (x :: xs)
      = (do
          let (s', y) ← f s x
          let (s'', ys) ← mapAccumLM f s' xs
          pure (s'', y :: ys)) := by
  -- both sides reduce to the same nested case analysis
  rw [mapAccumLM_cons]
  cases hf : f s x with
  | error e => rfl
  | ok p =>
    obtain ⟨s', y⟩ := p
    show (match mapAccumLM f s' xs with
        | .error e => .error e
        | .ok (s'', ys) => .ok (s'', y :: ys))
      = (mapAccumLM f s' xs >>= fun q => pure (q.1, y :: q.2))
    cases mapAccumLM f s' xs with
    | error e => rfl
    | ok q => rfl
example (f : σ → α → Except ε (σ × β)) (s s'' : σ) (x : α) (xs : List α) (ys : List β) :
    mapAccumLM f s (x :: xs) = .ok (s'', ys) ↔
      ∃ s' y ys', f s x = .ok (s', y) ∧ mapAccumLM f s' xs = .ok (s'', ys') ∧ ys = y :: ys' :=
  mapAccumLM_cons_eq_ok f s s'' x xs ys
example (f : σ → α → Except ε (σ × β)) (s s' : σ) (xs : List α) (ys : List β)
    (h : mapAccumLM f s xs = .ok (s', ys)) : ys.length = xs.length :=
  length_of_mapAccumLM_eq_ok f s s' xs ys h

-- `minimumBy`
example (lt : α → α → Bool) (xs : List α) : minimumBy lt xs = none ↔ xs = [] :=
  minimumBy_eq_none_iff lt xs
example (lt : α → α → Bool) (xs : List α) (m : α) (h : minimumBy lt xs = some m) : m ∈ xs :=
  minimumBy_mem lt xs m h
example (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (xs : List α) (m : α) (h : minimumBy lt xs = some m) : ∀ y ∈ xs, lt y m = false :=
  minimumBy_not_lt lt hirr htrans xs m h

end Accum

-- `signum`
example (q : SimplexNum) : signum q = 0 ↔ q = 0 := signum_eq_zero_iff q
example (q : SimplexNum) : signum q = 1 ↔ 0 < q := signum_eq_one_iff q
example (q : SimplexNum) : signum q = -1 ↔ q < 0 := signum_eq_neg_one_iff q
example (a b : SimplexNum) :
    signum a = signum b ↔ (a < 0 ∧ b < 0) ∨ (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b) :=
  signum_eq_signum_iff a b
example (c r : SimplexNum) (h : ¬(r ≠ 0 ∧ signum c ≠ signum r)) : 0 ≤ r / c :=
  div_nonneg_of_signum_eq c r h

/-! ## `LinearExpr.lean` -/

-- `coeff` is the agreed definition.
example (expr : VarLitMapSum) (var : Var) : coeff expr var = expr.getD var 0 := rfl

-- Item 1 and 4(a).
example (expr : VarLitMapSum) (v : Var) : coeff expr v = expr[v]?.getD 0 := coeff_eq_getElem?_getD expr v
example (expr : VarLitMapSum) (v : Var) (c : SimplexNum) : expr[v]? = some c → coeff expr v = c :=
  coeff_of_getElem?_eq_some
example (expr : VarLitMapSum) (v : Var) : expr[v]? = none → coeff expr v = 0 :=
  coeff_of_getElem?_eq_none
example (expr : VarLitMapSum) (v : Var) (h : v ∉ expr) : coeff expr v = 0 := coeff_of_not_mem h
example (v : Var) : coeff ∅ v = 0 := coeff_empty v
example (expr : VarLitMapSum) (k v : Var) (c : SimplexNum) :
    coeff (expr.insert k c) v = if k = v then c else coeff expr v := coeff_insert expr k v c
example (expr : VarLitMapSum) (k v : Var) :
    coeff (expr.erase k) v = if k = v then 0 else coeff expr v := coeff_erase expr k v
example (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (hf : f 0 = 0) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = f (coeff expr v) := coeff_map expr f hf v
example (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = if v ∈ expr then f (coeff expr v) else 0 :=
  coeff_map' expr f v
example (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (v : Var) :
    coeff (expr.filter p) v = if p v (coeff expr v) then coeff expr v else 0 :=
  coeff_filter expr p v
example (expr : VarLitMapSum) (k v : Var) (f : Option SimplexNum → Option SimplexNum) :
    coeff (expr.alter k f) v = if k = v then (f expr[k]?).getD 0 else coeff expr v :=
  coeff_alter expr k v f
example (expr : VarLitMapSum) (k v : Var) (c : SimplexNum) :
    coeff (insertWith (· + ·) k c expr) v = coeff expr v + if k = v then c else 0 :=
  coeff_insertWith_add expr k v c
example (expr : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (withoutKeys expr ks) v = if v ∈ ks then 0 else coeff expr v := coeff_withoutKeys expr ks v
example (expr : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (restrictKeys expr ks) v = if v ∈ ks then coeff expr v else 0 :=
  coeff_restrictKeys expr ks v
example (a b : VarLitMapSum) (v : Var) :
    coeff (combineVarLitMapSums a b) v = coeff a v + coeff b v := coeff_combineVarLitMapSums a b v
example (ms : List VarLitMap) (v : Var) :
    coeff (foldVarLitMap ms) v = (ms.map (coeff · v)).sum := coeff_foldVarLitMap ms v

-- Item 2 (Revision 2 item 1). `bound` was renamed `keyBound`; same definition.
example (expr : VarLitMapSum) : keyBound expr = expr.keys.foldl max 0 + 1 := rfl
example (expr : VarLitMapSum) (x : Assignment) (n : Nat) (hn : keyBound expr ≤ n) :
    evalLinear expr x = ((List.range n).map (fun v => coeff expr v * x v)).sum :=
  evalLinear_eq_sum_range expr x n hn
example (a b : VarLitMapSum) (x : Assignment) (h : ∀ var, coeff a var = coeff b var) :
    evalLinear a x = evalLinear b x := evalLinear_congr_coeff a b x h
example (a b c : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff c var = coeff a var + coeff b var) :
    evalLinear c x = evalLinear a x + evalLinear b x := evalLinear_add_of_coeff a b c x h
example (a b : VarLitMapSum) (k : SimplexNum) (x : Assignment)
    (h : ∀ var, coeff b var = k * coeff a var) : evalLinear b x = k * evalLinear a x :=
  evalLinear_mul_of_coeff a b k x h
example (a : VarLitMapSum) (w : Var) (c : SimplexNum) (x : Assignment)
    (h : ∀ var, coeff a var = if var = w then c else 0) : evalLinear a x = c * x w :=
  evalLinear_single_of_coeff a w c x h
example (x : Assignment) : evalLinear ∅ x = 0 := evalLinear_empty x
example (expr : VarLitMapSum) (x : Assignment) (h : ∀ v, coeff expr v = 0) : evalLinear expr x = 0 :=
  evalLinear_eq_zero_of_coeff expr x h

-- Item 3.
example (expr : VarLitMapSum) (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear (expr.insert v c) x = evalLinear expr x + (c - coeff expr v) * x v :=
  evalLinear_insert expr v c x
example (expr : VarLitMapSum) (v : Var) (x : Assignment) :
    evalLinear (expr.erase v) x = evalLinear expr x - coeff expr v * x v := evalLinear_erase expr v x
example (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = k * evalLinear expr x :=
  evalLinear_map_mul_left expr k x
example (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c * k)) x = evalLinear expr x * k :=
  evalLinear_map_mul_right expr k x
example (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c / k)) x = evalLinear expr x / k := evalLinear_map_div expr k x
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => -c)) x = -evalLinear expr x := evalLinear_map_neg expr x
example (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => (-c) / k)) x = -evalLinear expr x / k :=
  evalLinear_map_neg_div expr k x
example (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (k : SimplexNum)
    (hf : ∀ c, f c = k * c) (x : Assignment) :
    evalLinear (expr.map (fun _ c => f c)) x = k * evalLinear expr x :=
  evalLinear_map_of_linear expr f k hf x
example (a b : VarLitMapSum) (x : Assignment) :
    evalLinear (combineVarLitMapSums a b) x = evalLinear a x + evalLinear b x :=
  evalLinear_combineVarLitMapSums a b x
example (ms : List VarLitMap) (x : Assignment) :
    evalLinear (foldVarLitMap ms) x = (ms.map (evalLinear · x)).sum := evalLinear_foldVarLitMap ms x
example (expr : VarLitMapSum) (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear (insertWith (· + ·) v c expr) x = evalLinear expr x + c * x v :=
  evalLinear_insertWith_add expr v c x
example (expr : VarLitMapSum) (ks : TreeSet Var) (x : Assignment) :
    evalLinear expr x = evalLinear (withoutKeys expr ks) x + evalLinear (restrictKeys expr ks) x :=
  evalLinear_withoutKeys_add_restrictKeys expr ks x
example (expr : VarLitMapSum) (ks : TreeSet Var) (x : Assignment) (h : ∀ v ∈ ks, x v = 0) :
    evalLinear (withoutKeys expr ks) x = evalLinear expr x :=
  evalLinear_withoutKeys_of_assignment_eq_zero expr ks x h
example (expr : VarLitMapSum) (ks : TreeSet Var) (x : Assignment)
    (h : ∀ v ∈ ks, coeff expr v = 0) : evalLinear (withoutKeys expr ks) x = evalLinear expr x :=
  evalLinear_withoutKeys_of_coeff_eq_zero expr ks x h
example (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear ((∅ : VarLitMapSum).insert v c) x = c * x v := evalLinear_singleton v c x

-- Item 4.
example (expr : VarLitMapSum) (x y : Assignment) (h : ∀ v, coeff expr v ≠ 0 → x v = y v) :
    evalLinear expr x = evalLinear expr y := evalLinear_congr expr x y h
example (expr : VarLitMapSum) (x y : Assignment) (h : ∀ v ∈ expr, x v = y v) :
    evalLinear expr x = evalLinear expr y := evalLinear_congr_of_mem expr x y h
example (expr : VarLitMapSum) (x : Assignment) (w : Var) (a : SimplexNum) :
    evalLinear expr (fun v => if v = w then a else x v)
      = evalLinear expr x + coeff expr w * (a - x w) := evalLinear_update expr x w a
example (expr : VarLitMapSum) (x : Assignment) (w : Var) (a : SimplexNum) (hw : w ∉ expr) :
    evalLinear expr (fun v => if v = w then a else x v) = evalLinear expr x :=
  evalLinear_update_of_not_mem expr x w a hw
example (expr : VarLitMapSum) (x d : Assignment) (t : SimplexNum) :
    evalLinear expr (fun v => x v + t * d v) = evalLinear expr x + t * evalLinear expr d :=
  evalLinear_add_mul expr x d t

-- Item 5.
example (m : VarLitMap) : assignmentOf m = coeff m := assignmentOf_eq_coeff m
example (v : Var) : assignmentOf ∅ v = 0 := assignmentOf_empty v
example (m : VarLitMap) (k v : Var) (c : SimplexNum) :
    assignmentOf (m.insert k c) v = if k = v then c else assignmentOf m v :=
  assignmentOf_insert m k v c
example (m : VarLitMap) (k v : Var) :
    assignmentOf (m.erase k) v = if k = v then 0 else assignmentOf m v := assignmentOf_erase m k v
example (m : VarLitMap) (ks : TreeSet Var) (v : Var) :
    assignmentOf (restrictKeys m ks) v = if v ∈ ks then assignmentOf m v else 0 :=
  assignmentOf_restrictKeys m ks v

-- Revision 2 item 4 (b), (c), (d), (f).
example (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : ∃ c, expr[k]? = some c ∧ p k c = true :=
  minKey?_filter_eq_some expr p k h
example (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (h : (expr.filter p).minKey? = none) (k : Var) (c : SimplexNum) (hc : expr[k]? = some c) :
    p k c = false := minKey?_filter_eq_none expr p h k c hc
example {σ : Type u} (expr : VarLitMapSum) (step : Var → SimplexNum → σ → σ) (init : σ)
    (val : σ → SimplexNum) (g : Assignment)
    (hstep : ∀ v c acc, val (step v c acc) = val acc + c * g v) :
    val (expr.foldr step init) = val init + evalLinear expr g :=
  foldr_eq_add_evalLinear expr step init val g hstep
-- `evalLinear_eq_sum` under the plain name is the `SpecSanity` lemma.
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear expr x = (expr.toList.map (fun p => p.2 * x p.1)).sum :=
  Linear.Simplex.evalLinear_eq_sum expr x
example : @Linear.Simplex.evalLinear_eq_sum = @Linear.Simplex.SpecSanity.evalLinear_eq_sum := rfl
example (expr : VarLitMapSum) :
    expr.toList.all (fun entry => entry.2 == 0) = true ↔ ∀ v, coeff expr v = 0 :=
  toList_all_eq_zero_iff expr
example {α : Type u} (l : List α) (f g : α → SimplexNum) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := sum_map_add l f g
example {α : Type u} (l : List α) (k : SimplexNum) (f : α → SimplexNum) :
    (l.map (fun a => k * f a)).sum = k * (l.map f).sum := sum_map_mul_left l k f
example {α : Type u} (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := sum_map_eq_zero l f h
-- The scratch `sum_map_single` (for `Var`) is the instance of the generic one.
example (l : List Var) (hnd : l.Nodup) (w : Var) (hw : w ∈ l) (c : SimplexNum) :
    (l.map (fun v => if v = w then c else 0)).sum = c := sum_map_single l hnd w hw c
example {l₁ l₂ : List SimplexNum} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := SpecSanity.perm_sum_eq h

/-! ## The three names shared with `SpecSanity`: the new lemma implies the old one -/

example (expr : VarLitMapSum) (h : expr.isEmpty) (x : Assignment) : evalLinear expr x = 0 :=
  evalLinear_eq_zero_of_coeff expr x
    (fun v => coeff_of_not_mem (TreeMap.isEmpty_iff_forall_not_mem.mp h v))
example (expr : VarLitMapSum) (var : Var) (c : SimplexNum) (x : Assignment) (h : var ∉ expr) :
    evalLinear (expr.insert var c) x = c * x var + evalLinear expr x := by
  rw [evalLinear_insert_of_not_mem expr var c x h, Rat.add_comm]

end ReviewStatements

/-! ## Axioms: a sample chosen by the reviewer (the leaves and the deepest results) -/

open Linear.Simplex in
#print axioms evalLinear_eq_sum_range
open Linear.Simplex in
#print axioms evalLinear_insert
open Linear.Simplex in
#print axioms evalLinear_erase
open Linear.Simplex in
#print axioms evalLinear_map_neg_div
open Linear.Simplex in
#print axioms evalLinear_foldVarLitMap
open Linear.Simplex in
#print axioms evalLinear_withoutKeys_of_assignment_eq_zero
open Linear.Simplex in
#print axioms evalLinear_update
open Linear.Simplex in
#print axioms evalLinear_add_mul
open Linear.Simplex in
#print axioms foldr_eq_add_evalLinear
open Linear.Simplex in
#print axioms toList_all_eq_zero_iff
open Linear.Simplex in
#print axioms minKey?_filter_eq_none
open Linear.Simplex in
#print axioms getElem?_combineVarLitMapSums
open Linear.Simplex in
#print axioms mem_unions_map
open Linear.Simplex in
#print axioms mapAccumLM_cons_eq_ok
open Linear.Simplex in
#print axioms minimumBy_not_lt
open Linear.Simplex in
#print axioms div_nonneg_of_signum_eq
open Linear.Simplex in
#print axioms signum_eq_signum_iff
open Linear.Simplex in
#print axioms coeff
open Linear.Simplex in
#print axioms keyBound

/-! Every constant of the two modules, auxiliary ones included: own walk, own allow-list. -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := [`Linear.Simplex.Proofs.MapLemmas, `Linear.Simplex.Proofs.LinearExpr]
  let mut n := 0
  let mut axiomDecls : Array Name := #[]
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless mods.contains env.header.moduleNames[idx.toNat]! do continue
    n := n + 1
    if info matches .axiomInfo _ then axiomDecls := axiomDecls.push name
    if info matches .opaqueInfo _ then axiomDecls := axiomDecls.push name
    let axs ← collectAxioms name
    for a in axs do
      unless used.contains a do used := used.push a
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      bad := bad.push (name, axs)
  IO.println s!"{n} constants in the two modules; axioms used anywhere: {used}"
  IO.println s!"axiom/opaque declarations in the two modules: {axiomDecls}"
  IO.println s!"constants with other axioms: {bad}"
