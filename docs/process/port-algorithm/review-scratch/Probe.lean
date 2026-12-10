import Linear.Simplex.Util
import Linear.Simplex.Spec

/-!
Reviewer scratch (round 1): small probes. Run from the worktree root:

    nix develop -c lake env lean docs/process/port-algorithm/review-scratch/Probe.lean
-/

/-! ## Outside the namespace -/

-- No `Ord Rat` leaks out of the library.
example : True := by
  fail_if_success have : Ord Rat := inferInstance
  trivial

-- Core orders lists but not pairs, so the scoped pair instance is needed too.
example : True := by
  fail_if_success have : Ord (Nat × Nat) := inferInstance
  trivial
#synth Ord (List Nat)

-- A proof file that does not open `Linear.Simplex` can still use `TreeMap`
-- lemmas about the `ConstraintKey` map: the comparator is part of the type and
-- `TransCmp` is found for it.
example (cs : List Linear.Simplex.PolyConstraint) (c : Linear.Simplex.PolyConstraint)
    (s : Linear.Simplex.RelationSummary) :
    ((Linear.Simplex.simplifySystem.summaries cs).insert (Linear.Simplex.constraintKey c) s).contains
      (Linear.Simplex.constraintKey c) = true := by
  simp

-- But the type of that map cannot be written without the scoped instances:
-- "could not synthesize default value for parameter 'cmp'" (expected error).
example (m : Std.TreeMap Linear.Simplex.ConstraintKey Nat) : m = m := rfl

open Linear.Simplex Std

/-! ## Accepted departure: division by zero -/

-- The Haskell throws `Ratio has zero denominator` on this tableau (see
-- `divzero.ghci`); the Lean returns zeros.
#eval
  let lhs : VarLitMapSum := TreeMap.ofList ([(1, 0), (2, 1)] : List (Var × SimplexNum))
  let t : Tableau := TreeMap.ofList [(1, TableauRow.mk lhs 3)]
  (tableauInDictionaryForm t).toList.map fun (k, v) => (k, v.varMapSum.toList, v.constant)

/-! ## Claims in the step 0 report -/

example (m : TreeMap Var β) (k : Var) : k ∈ keysSet m ↔ k ∈ m := by simp [keysSet]

example (f : σ → α → σ × β) (s : σ) : mapAccumL f s [] = (s, []) := rfl

example (f : σ → α → σ × β) (s : σ) (x : α) (xs : List α) :
    mapAccumL f s (x :: xs)
      = (let (s', y) := f s x; let (s'', ys) := mapAccumL f s' xs; (s'', y :: ys)) := rfl

-- The "elaboration trap": reproduced (expected error: "could not synthesize
-- default value for parameter 'cmp'").
example (ss tt : List (TreeSet Var)) : unions (ss ++ tt) = unions (ss ++ tt) := rfl

-- Writing the comparator out avoids it.
example (ss tt : List (TreeSet Var compare)) : unions (ss ++ tt) = unions (ss ++ tt) := rfl

/-! ## More lemmas, to see how the remaining definitions unfold -/

theorem mem_unions (ss : List (TreeSet Var compare)) (k : Var) :
    k ∈ unions ss ↔ ∃ s ∈ ss, k ∈ s := by
  have key : ∀ (acc : TreeSet Var compare),
      k ∈ ss.foldl (fun acc s => acc ∪ s) acc ↔ k ∈ acc ∨ ∃ s ∈ ss, k ∈ s := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      intro acc
      rw [List.foldl_cons, ih, TreeSet.mem_union_iff]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  simpa [unions] using key ∅

theorem getElem?_tableauInDictionaryForm (t : Tableau) (k : Var) :
    (tableauInDictionaryForm t)[k]?
      = t[k]?.map fun row =>
          { varMapSum := (row.lhs.erase k).map (fun _ c => (-c) / (row.lhs[k]?).getD 1)
            constant := row.rhs / (row.lhs[k]?).getD 1 } := by
  simp [tableauInDictionaryForm, TreeMap.getElem?_map]

theorem signum_mul_self (q : SimplexNum) : signum q = 0 ↔ q = 0 := by
  unfold signum
  split
  · rename_i h
    constructor
    · intro h'; exact absurd h' (by decide)
    · intro h'; rw [h'] at h; exact absurd h (by decide)
  · split <;> rename_i h' <;> simp [h'] <;> decide

theorem minimumBy_mem (lt : α → α → Bool) (xs : List α) (x : α)
    (h : minimumBy lt xs = some x) : x ∈ xs := by
  cases xs with
  | nil => simp [minimumBy] at h
  | cons y ys =>
    simp only [minimumBy, Option.some.injEq] at h
    subst h
    have key : ∀ (b : α), ys.foldl (fun best y => if lt y best then y else best) b ∈ b :: ys := by
      induction ys with
      | nil => simp
      | cons z zs ih =>
        intro b
        rw [List.foldl_cons]
        have := ih (if lt z b then z else b)
        split at this <;> simp_all <;> grind
    exact key y

theorem mem_insertWith {α β} {cmp : α → α → Ordering} [TransCmp cmp]
    (f : β → β → β) (k k' : α) (v : β) (m : TreeMap α β cmp) :
    k' ∈ insertWith f k v m ↔ cmp k k' = .eq ∨ k' ∈ m := by
  simp only [insertWith, TreeMap.mem_alter]
  by_cases h : cmp k k' = .eq
  · simp [h]; cases m[k]? <;> simp
  · simp [h]

/-- The keys of `summaries` are the keys of the constraints. Short once
`insertWith` has a membership lemma; unfolding `insertWith` here instead runs
into its anonymous matcher. -/
theorem keys_summaries (cs : List PolyConstraint) (c : PolyConstraint) :
    constraintKey c ∈ simplifySystem.summaries cs ↔ ∃ c' ∈ cs, constraintKey c' = constraintKey c := by
  have key : ∀ (acc : TreeMap ConstraintKey RelationSummary),
      constraintKey c ∈ cs.foldl
          (fun acc constraint =>
            insertWith mergeRelationSummary (constraintKey constraint)
              (singleRelationSummary (constraintKind constraint)) acc) acc
        ↔ constraintKey c ∈ acc ∨ ∃ c' ∈ cs, constraintKey c' = constraintKey c := by
    induction cs with
    | nil => simp
    | cons d ds ih =>
      intro acc
      rw [List.foldl_cons, ih, mem_insertWith]
      simp only [List.mem_cons, exists_eq_or_imp, LawfulEqCmp.compare_eq_iff_eq]
      grind
  simpa [simplifySystem.summaries] using key ∅

/-- The list key fits the spec: constraints with one key have the same value
and the same right-hand side (`evalLinear` is a fold, so it only sees
`toList`). -/
theorem evalLinear_eq_of_constraintKey_eq (c c' : PolyConstraint) (x : Assignment)
    (h : constraintKey c = constraintKey c') :
    evalLinear c.lhs x = evalLinear c'.lhs x ∧ c.rhs = c'.rhs := by
  simp only [constraintKey, Prod.mk.injEq] at h
  simp [evalLinear, TreeMap.foldl_eq_foldl_toList, h.1, h.2]
