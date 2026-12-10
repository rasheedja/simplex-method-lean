import Linear.Simplex.Solver.TwoPhase

/-!
Reviewer scratch (round 1, provability): facts the soundness and termination
proofs will need early, to see how the definitions of `TwoPhase.lean` unfold.
Run from the worktree root:

    nix develop -c lake env lean docs/process/port-two-phase/review-scratch/prove/Prove.lean

Nothing here is assumed: every statement is proved. The section numbers are
those of the provability part of the review. Section 1 comes before the helpers of section 0 on purpose, so
that B's `simp [simplexPivot, h]; rfl` claims are checked without the
reviewer's own simp lemmas in scope.
-/

open Linear.Simplex Std

namespace Review

/-! ## 1. `simplexPivot`: the fuel equations -/

-- B's claim: `rfl`.
theorem simplexPivot_zero (v : Var) (d : Dict) : simplexPivot 0 v d = .error .outOfFuel := rfl

/-- The unfolding equation for `fuel + 1`, with the final bind written out. -/
theorem simplexPivot_succ (fuel : Nat) (v : Var) (d : Dict) :
    simplexPivot (fuel + 1) v d =
      match d[v]? with
      | none => .error (.impossible "simplexPivot: objective row missing from the dictionary")
      | some objectiveRow =>
        match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? with
        | none => .ok (some d)
        | some pivotNonBasicVar =>
          match simplexPivot.ratioTest v d pivotNonBasicVar with
          | none => .ok none
          | some pivotBasicVar =>
            match pivot pivotBasicVar pivotNonBasicVar d with
            | .error err => .error err
            | .ok pivotedDict => simplexPivot fuel v pivotedDict := by
  rw [simplexPivot]
  cases d[v]? with
  | none => rfl
  | some objectiveRow =>
    dsimp only
    cases (objectiveRow.varMapSum.filter (fun _ coeff => decide (coeff > 0))).minKey? with
    | none => rfl
    | some pivotNonBasicVar =>
      dsimp only
      cases simplexPivot.ratioTest v d pivotNonBasicVar with
      | none => rfl
      | some pivotBasicVar =>
        dsimp only
        cases pivot pivotBasicVar pivotNonBasicVar d <;> rfl

-- B's claim: `simp [simplexPivot, h]; rfl`.
theorem simplexPivot_missing_row (fuel : Nat) (v : Var) (d : Dict) (h : d[v]? = none) :
    simplexPivot (fuel + 1) v d
      = .error (.impossible "simplexPivot: objective row missing from the dictionary") := by
  simp [simplexPivot, h]; rfl

-- B's claim: `simp [simplexPivot, h]; rfl`, with both hypotheses in `h`.
theorem simplexPivot_optimal (fuel : Nat) (v : Var) (d : Dict) (row : DictValue)
    (h : d[v]? = some row)
    (hopt : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) :
    simplexPivot (fuel + 1) v d = .ok (some d) := by
  simp [simplexPivot, h, hopt]; rfl

/-! ## 0. Helpers the proof files will need on day one

Core 4.36 has no lemma that turns `x >>= f = .ok b` in `Except` into its two
halves, and none for `pure`/`throw` against `.ok`. These three are enough for
everything below. -/

theorem bind_eq_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem pure_eq_ok {ε α} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

@[simp] theorem throw_ne_ok {ε α} {e : ε} {b : α} : (throw e : Except ε α) ≠ .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem ok_bind {ε α β} (a : α) (f : α → Except ε β) : ((.ok a : Except ε α) >>= f) = f a := rfl

/-- If the first step gives the same `ok` value, so does the whole bind. -/
theorem bind_congr_ok {ε α β} {x x' : Except ε α} {f : α → Except ε β} {b : β}
    (hx : ∀ a, x = .ok a → x' = .ok a) (h : (x >>= f) = .ok b) : (x' >>= f) = .ok b := by
  obtain ⟨a, ha, hf⟩ := bind_eq_ok.1 h
  rw [hx a ha]; exact hf

/-- Lifted from the `Util` review (`port-algorithm/review-scratch/Prove.lean`). -/
theorem getElem?_withoutKeys {α β} {cmp : α → α → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]
    (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    (withoutKeys m ks)[k]? = if k ∈ ks then none else m[k]? := by
  simp only [withoutKeys, TreeMap.getElem?_filter', TreeSet.mem_iff_contains]
  cases ks.contains k <;> cases m[k]? <;> simp [Option.filter]

theorem mem_withoutKeys {α β} {cmp : α → α → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]
    (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    k ∈ withoutKeys m ks ↔ k ∈ m ∧ k ∉ ks := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_withoutKeys, TreeMap.mem_iff_isSome_getElem?]
  by_cases h : k ∈ ks <;> simp [h]

/-- Lifted from the `Util` review (`Probe.lean`). -/
theorem minimumBy_mem {α} (lt : α → α → Bool) (xs : List α) (x : α)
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

/-! ## 2. `pivot` -/

/-- The exact shape of a successful pivot. -/
theorem pivot_eq_ok_iff (l e : Var) (d d' : Dict) :
    pivot l e d = .ok d' ↔
      ∃ row coeff, d[l]? = some row ∧ row.varMapSum[e]? = some coeff ∧
        d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row coeff) := by
  unfold pivot
  split
  next h => simp [h]
  next row h =>
    split
    next coeff h' => simp [h, h', pure, Except.pure, eq_comm]
    next h' => simp [h, h']

theorem mem_updatedRows (l e : Var) (d : Dict) (r : DictValue) (k : Var) :
    k ∈ pivot.updatedRows l e d r ↔ k = e ∨ (k ≠ l ∧ k ∈ d) := by
  simp only [pivot.updatedRows, TreeMap.mem_insert, TreeMap.mem_map, TreeMap.mem_erase,
    compare_eq_iff_eq, ne_eq, @eq_comm _ e k, @eq_comm _ l k]

/-- The keys of the pivoted dictionary: those of `d`, minus `l`, plus `e`. -/
theorem mem_of_pivot_eq_ok {l e : Var} {d d' : Dict} (h : pivot l e d = .ok d') (k : Var) :
    k ∈ d' ↔ k = e ∨ (k ≠ l ∧ k ∈ d) := by
  obtain ⟨row, coeff, -, -, rfl⟩ := (pivot_eq_ok_iff l e d d').1 h
  exact mem_updatedRows l e d _ k

theorem entering_mem_of_pivot_eq_ok {l e : Var} {d d' : Dict} (h : pivot l e d = .ok d') :
    e ∈ d' :=
  (mem_of_pivot_eq_ok h e).2 (Or.inl rfl)

theorem leaving_not_mem_of_pivot_eq_ok {l e : Var} {d d' : Dict} (h : pivot l e d = .ok d')
    (hne : l ≠ e) : l ∉ d' := by
  rw [mem_of_pivot_eq_ok h]
  rintro (h1 | ⟨h1, -⟩)
  · exact hne h1
  · exact h1 rfl

/-- Row level: the new row of the entering variable, and every other row. -/
theorem getElem?_updatedRows (l e : Var) (d : Dict) (r : DictValue) (k : Var) :
    (pivot.updatedRows l e d r)[k]? =
      if k = e then some r
      else if k = l then none
      else (d[k]?).map (pivot.substitute e r) := by
  simp only [pivot.updatedRows, TreeMap.getElem?_insert, TreeMap.getElem?_map,
    TreeMap.getElem?_erase, compare_eq_iff_eq, @eq_comm _ e k, @eq_comm _ l k]
  split
  · rfl
  · split <;> rfl

/-- The sum of two optional coefficients, as `M.unionWith (+)` combines them. -/
def addCoeff : Option SimplexNum → Option SimplexNum → Option SimplexNum
  | x, none => x
  | none, some y => some y
  | some x, some y => some (x + y)

/-- Lifted from the `Util` review, restated with `addCoeff` so that `rw` and
`simp` can use it (an inline `match` in the statement gets its own matcher). -/
theorem getElem?_foldl_alter (l : List (Var × SimplexNum)) (a : VarLitMap) (k : Var)
    (hd : l.Pairwise (fun p q => ¬ compare p.1 q.1 = .eq)) :
    (l.foldl
        (fun acc p => acc.alter p.1 (fun | none => some p.2 | some old => some (old + p.2))) a)[k]?
      = addCoeff a[k]? ((l.find? (compare ·.1 k == .eq)).map (·.2)) := by
  induction l generalizing a with
  | nil =>
    simp only [List.foldl_nil, List.find?_nil, Option.map_none]
    cases a[k]? <;> rfl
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
    (combineVarLitMapSums a b)[k]? = addCoeff a[k]? b[k]? := by
  rw [combineVarLitMapSums, TreeMap.foldl_eq_foldl_toList]
  refine (getElem?_foldl_alter _ _ _ TreeMap.distinct_keys_toList).trans ?_
  cases hb : b[k]? with
  | none =>
    have : b.toList.find? (compare ·.1 k == .eq) = none := by
      rw [TreeMap.find?_toList_eq_none_iff_not_mem, TreeMap.mem_iff_isSome_getElem?, hb]; simp
    rw [this]; rfl
  | some y =>
    have : b.toList.find? (compare ·.1 k == .eq) = some (k, y) := by
      rw [TreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some]
      refine ⟨?_, hb⟩
      have hk : k ∈ b := by rw [TreeMap.mem_iff_isSome_getElem?, hb]; rfl
      simp [TreeMap.getKey?_eq_some_iff, hk]
    rw [this]; rfl

/-- The coefficients of the pivot row. -/
theorem getElem?_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (k : Var) :
    (pivot.pivotEnteringRow l e row c).varMapSum[k]? =
      if k = l then some (-1 / -c)
      else if k = e then none
      else (row.varMapSum[k]?).map (· / -c) := by
  simp only [pivot.pivotEnteringRow, pivot.filterOutEnteringVarTerm,
    pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff, TreeMap.getElem?_map,
    TreeMap.getElem?_insert, TreeMap.getElem?_erase, compare_eq_iff_eq, @eq_comm _ l k,
    @eq_comm _ e k]
  split
  · rfl
  · split <;> rfl

/-- The coefficients of a row after the pivot equation is substituted into it. -/
theorem getElem?_substitute (e : Var) (r row : DictValue) (s : SimplexNum)
    (hs : row.varMapSum[e]? = some s) (k : Var) :
    (pivot.substitute e r row).varMapSum[k]? =
      addCoeff ((r.varMapSum[k]?).map (s * ·)) (if k = e then none else row.varMapSum[k]?) := by
  simp only [pivot.substitute, hs, getElem?_combineVarLitMapSums, pivot.filterOutEnteringVarTerm,
    TreeMap.getElem?_map, TreeMap.getElem?_erase, compare_eq_iff_eq, @eq_comm _ e k]

theorem substitute_of_not_mem (e : Var) (r row : DictValue) (h : row.varMapSum[e]? = none) :
    pivot.substitute e r row = row := by
  simp [pivot.substitute, h]

theorem substitute_constant (e : Var) (r row : DictValue) (s : SimplexNum)
    (hs : row.varMapSum[e]? = some s) :
    (pivot.substitute e r row).constant = s * r.constant + row.constant := by
  simp [pivot.substitute, hs]

/-! ## 3. An `ok (some _)` from `simplexPivot` is optimal -/

/-- No coefficient of the row is positive. -/
def NoPositive (row : DictValue) : Prop :=
  ∀ (k : Var) (c : SimplexNum), row.varMapSum[k]? = some c → c ≤ 0

theorem noPositive_of_minKey?_eq_none (row : DictValue)
    (h : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) : NoPositive row := by
  intro k c hk
  rw [TreeMap.minKey?_eq_none_iff, TreeMap.isEmpty_filter_iff] at h
  have hmem : k ∈ row.varMapSum := by rw [TreeMap.mem_iff_isSome_getElem?, hk]; rfl
  have := h k hmem
  have hc : row.varMapSum[k] = c := by
    have := TreeMap.getElem?_eq_some_getElem hmem
    rw [hk] at this
    exact (Option.some.inj this).symm
  rw [hc] at this
  exact Rat.not_lt.1 (by simpa using this)

-- Directly against the definition: `rw [simplexPivot]`, `split`, `bind_eq_ok`.
theorem simplexPivot_optimal_row {fuel : Nat} {v : Var} {d d' : Dict}
    (h : simplexPivot fuel v d = .ok (some d')) : ∃ row, d'[v]? = some row ∧ NoPositive row := by
  induction fuel generalizing d with
  | zero => cases h
  | succ fuel ih =>
    rw [simplexPivot] at h
    split at h
    · exact absurd h throw_ne_ok
    next objectiveRow hrow =>
      split at h
      next hmin =>
        obtain rfl : d = d' := by simpa using h
        exact ⟨objectiveRow, hrow, noPositive_of_minKey?_eq_none _ hmin⟩
      next e hmin =>
        split at h
        · simp at h
        next b hb =>
          obtain ⟨pivoted, -, hrec⟩ := bind_eq_ok.1 h
          exact ih hrec

/-! ## 4. More fuel never changes an `ok` result -/

theorem simplexPivot_fuel_succ {fuel : Nat} {v : Var} {d : Dict} {r : Option Dict}
    (h : simplexPivot fuel v d = .ok r) : simplexPivot (fuel + 1) v d = .ok r := by
  induction fuel generalizing d with
  | zero => cases h
  | succ fuel ih =>
    rw [simplexPivot_succ] at h ⊢
    split at h
    · cases h
    next objectiveRow hrow =>
      split at h
      next hmin => exact h
      next e hmin =>
        split at h
        next hb => exact h
        next b hb =>
          split at h
          · cases h
          next pivoted hp => exact ih h

theorem simplexPivot_fuel_mono {fuel fuel' : Nat} {v : Var} {d : Dict} {r : Option Dict}
    (h : simplexPivot fuel v d = .ok r) (hle : fuel ≤ fuel') : simplexPivot fuel' v d = .ok r := by
  induction hle with
  | refl => exact h
  | step _ ih => exact simplexPivot_fuel_succ ih

/-! The same for every function that takes fuel, up to `twoPhaseSimplex`
(plan rule 6: each call of `simplexPivot` gets the full amount). -/

theorem runPhaseOne_fuel_mono {fuel fuel' : Nat} {rv : TreeSet Var} {cs : List PolyConstraint}
    {r : Option FeasibleSystem} (h : runPhaseOne fuel rv cs = .ok r) (hle : fuel ≤ fuel') :
    runPhaseOne fuel' rv cs = .ok r := by
  unfold runPhaseOne at h ⊢
  dsimp only at h ⊢
  obtain ⟨built, hbuilt, h⟩ := bind_eq_ok.1 h
  rw [hbuilt, ok_bind]
  split
  · simpa [*] using h
  next hne =>
    simp only [hne] at h
    exact bind_congr_ok (fun _ ha => simplexPivot_fuel_mono ha hle) h

theorem findFeasibleSolutionReserving_fuel_mono {fuel fuel' : Nat} {rv : TreeSet Var}
    {cs : List PolyConstraint} {r : Option FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel rv cs = .ok r) (hle : fuel ≤ fuel') :
    findFeasibleSolutionReserving fuel' rv cs = .ok r := by
  unfold findFeasibleSolutionReserving at h ⊢
  split
  · simpa [*] using h
  next heq => rw [heq] at h; exact runPhaseOne_fuel_mono h hle

theorem optimizeFeasibleSystem_fuel_mono {fuel fuel' : Nat} {obj : ObjectiveFunction}
    {fs : FeasibleSystem} {r : OptimisationOutcome}
    (h : optimizeFeasibleSystem fuel obj fs = .ok r) (hle : fuel ≤ fuel') :
    optimizeFeasibleSystem fuel' obj fs = .ok r :=
  bind_congr_ok (fun _ ha => simplexPivot_fuel_mono ha hle) h

theorem mapM_congr_ok {ε α β} {f g : α → Except ε β} (hfg : ∀ x y, f x = .ok y → g x = .ok y)
    {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) : xs.mapM g = .ok ys := by
  induction xs generalizing ys with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.mapM_cons] at h ⊢
    obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
    obtain ⟨ys', hys, h⟩ := bind_eq_ok.1 h
    rw [hfg x y hy, ok_bind, ih hys, ok_bind]
    exact h

theorem twoPhaseSimplex_fuel_mono {fuel fuel' : Nat} {dm : VarDomainMap}
    {objs : List ObjectiveFunction} {cs : List PolyConstraint} {r : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok r) (hle : fuel ≤ fuel') :
    twoPhaseSimplex fuel' dm objs cs = .ok r := by
  unfold twoPhaseSimplex at h ⊢
  dsimp only at h ⊢
  obtain ⟨mfs, hmfs, h⟩ := bind_eq_ok.1 h
  rw [findFeasibleSolutionReserving_fuel_mono hmfs hle, ok_bind]
  cases mfs with
  | none => exact h
  | some fs =>
    dsimp only at h ⊢
    refine bind_congr_ok (fun rs hrs => ?_) h
    refine mapM_congr_ok (fun pair res hres => ?_) hrs
    obtain ⟨origObj, transformedObj⟩ := pair
    exact bind_congr_ok (fun _ ha => optimizeFeasibleSystem_fuel_mono ha hle) hres

/-! ## 5. Through `runPhaseOne` (departure 1: value bindings are `let`s)

Three ways to get at the `let`-bound values, all of which work. -/

theorem findFeasibleSolutionReserving_of_contradiction (fuel : Nat) (rv : TreeSet Var)
    (cs : List PolyConstraint) (h : contradictingConstantConstraints cs ≠ []) :
    findFeasibleSolutionReserving fuel rv cs = .ok none := by
  unfold findFeasibleSolutionReserving
  split
  · rfl
  next heq => exact absurd heq h

-- `split` does not look under the `have`s that `unfold` leaves in front.
set_option linter.unusedVariables false in
example {fuel : Nat} {rv : TreeSet Var} {cs : List PolyConstraint}
    (h : runPhaseOne fuel rv cs = .ok none) : True := by
  unfold runPhaseOne at h
  fail_if_success split at h
  trivial

/-- (a) Inline everything with `dsimp only`. Works, but the hypothesis grows to
about 90 printed lines: the `maxVar` expression appears 12 times and the
`objectiveVar` expression 5 times. -/
theorem runPhaseOne_slackVars {fuel : Nat} {rv : TreeSet Var} {cs : List PolyConstraint}
    {fs : FeasibleSystem} (h : runPhaseOne fuel rv cs = .ok (some fs)) :
    fs.slackVars = (runPhaseOne.systemInStandardForm
      ((simplifySystem cs).filter (fun c => !isConstantConstraint c))
      ((rv ∪ collectAllVars [] cs).max?.getD 0)).2 := by
  unfold runPhaseOne at h
  dsimp only at h
  obtain ⟨⟨systemWithBasicVars, artificialVars⟩, hart, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  split at h
  · obtain rfl : _ = fs := by simpa using h
    rfl
  · obtain ⟨mPhase1Dict, hpivot, h⟩ := bind_eq_ok.1 h
    split at h
    next phase1Dict =>
      split at h
      · exact absurd h throw_ne_ok
      next row hrow =>
        split at h
        · obtain ⟨dict, hdict, h⟩ := bind_eq_ok.1 h
          obtain rfl : _ = fs := by simpa using h
          rfl
        · split at h
          · simp at h
          · exact absurd h throw_ne_ok
    · simp at h

/-- (b) `extract_lets` turns the `have`s into local definitions with the names
of the Haskell `where` bindings, and `split` then works. -/
theorem runPhaseOne_artificialVars_lt_objectiveVar {fuel : Nat} {rv : TreeSet Var}
    {cs : List PolyConstraint} {fs : FeasibleSystem}
    (h : runPhaseOne fuel rv cs = .ok (some fs)) :
    ∀ a ∈ fs.artificialVars, a < fs.objectiveVar := by
  unfold runPhaseOne at h
  extract_lets system variableConstraints maxVar at h
  split at h
  next systemWithSlackVars slackVars hstd =>
    extract_lets maxVarWithSlackVars at h
    obtain ⟨⟨systemWithBasicVars, artificialVars⟩, hart, h⟩ := bind_eq_ok.1 h
    dsimp -zeta only at h
    extract_lets artificialVarSet finalMaxVar dictionary artificialObjectiveRow objectiveVar
      phase1System at h
    have key : ∀ a ∈ artificialVars, a < objectiveVar := by
      intro a ha
      exact Nat.lt_succ_of_le (List.le_max?_getD_of_mem ha)
    split at h
    · obtain rfl : _ = fs := by simpa using h
      exact key
    · obtain ⟨mPhase1Dict, hpivot, h⟩ := bind_eq_ok.1 h
      split at h
      next phase1Dict =>
        extract_lets eliminated at h
        split at h
        · exact absurd h throw_ne_ok
        next row hrow =>
          split at h
          · obtain ⟨dict, hdict, h⟩ := bind_eq_ok.1 h
            obtain rfl : _ = fs := by simpa using h
            exact key
          · split at h
            · simp at h
            · exact absurd h throw_ne_ok
      · simp at h

/-! (c) Name the pieces in the proof file and bridge by `rfl`. -/

def p1MaxVar (rv : TreeSet Var) (cs : List PolyConstraint) : Var :=
  (rv ∪ collectAllVars [] cs).max?.getD 0

def p1Std (rv : TreeSet Var) (cs : List PolyConstraint) :
    List (Option Var × PolyConstraint) × List Var :=
  runPhaseOne.systemInStandardForm
    ((simplifySystem cs).filter (fun c => !isConstantConstraint c)) (p1MaxVar rv cs)

def p1MaxVarWithSlackVars (rv : TreeSet Var) (cs : List PolyConstraint) : Var :=
  (p1Std rv cs).2.max?.getD (p1MaxVar rv cs)

def p1ObjectiveVar (rv : TreeSet Var) (cs : List PolyConstraint) (artificialVars : List Var) :
    Var :=
  artificialVars.max?.getD (p1MaxVarWithSlackVars rv cs) + 1

/-- The second half of `runPhaseOne`, after the tableau is built. -/
def p1Finish (fuel : Nat) (slackVars : List Var) (objectiveVar : Var) (tableau : Tableau)
    (artificialVars : List Var) : Except SolverError (Option FeasibleSystem) :=
  let artificialVarSet := Std.TreeSet.ofList artificialVars
  let dictionary := tableauInDictionaryForm tableau
  if artificialVars.isEmpty then
    pure (some ⟨dictionary, slackVars, artificialVars, objectiveVar⟩)
  else do
    let mPhase1Dict ← simplexPivot fuel objectiveVar
      (dictionary.insert objectiveVar
        (runPhaseOne.createArtificialObjectiveRow dictionary artificialVars))
    match mPhase1Dict with
    | some phase1Dict =>
      match (phase1Dict.map
          (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet }))[objectiveVar]? with
      | none => throw (.impossible "findFeasibleSolution: objective row missing after phase one")
      | some row =>
        if row.constant = 0 then do
          let dict ← runPhaseOne.removeArtificialBasics artificialVars artificialVarSet phase1Dict
          pure (some ⟨dict, slackVars, artificialVars, objectiveVar⟩)
        else if row.constant < 0 then pure none
        else
          throw
            (.impossible
              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")
    | none => pure none

/-- The bridge: `runPhaseOne` is the named pieces, by `rfl`. -/
theorem runPhaseOne_eq (fuel : Nat) (rv : TreeSet Var) (cs : List PolyConstraint) :
    runPhaseOne fuel rv cs =
      (runPhaseOne.systemWithArtificialVars (p1Std rv cs).1 (p1MaxVarWithSlackVars rv cs)) >>=
        fun built => p1Finish fuel (p1Std rv cs).2 (p1ObjectiveVar rv cs built.2) built.1 built.2 :=
  rfl

/-- Everything an `ok (some _)` of the second half says. -/
theorem p1Finish_eq_ok_some {fuel : Nat} {slackVars : List Var} {objectiveVar : Var}
    {tableau : Tableau} {artificialVars : List Var} {fs : FeasibleSystem}
    (h : p1Finish fuel slackVars objectiveVar tableau artificialVars = .ok (some fs)) :
    fs.slackVars = slackVars ∧ fs.artificialVars = artificialVars ∧ fs.objectiveVar = objectiveVar ∧
      ((artificialVars = [] ∧ fs.dict = tableauInDictionaryForm tableau) ∨
       (artificialVars ≠ [] ∧ ∃ phase1Dict row,
          simplexPivot fuel objectiveVar
            ((tableauInDictionaryForm tableau).insert objectiveVar
              (runPhaseOne.createArtificialObjectiveRow (tableauInDictionaryForm tableau)
                artificialVars)) = .ok (some phase1Dict) ∧
          phase1Dict[objectiveVar]? = some row ∧ row.constant = 0 ∧
          runPhaseOne.removeArtificialBasics artificialVars (TreeSet.ofList artificialVars)
            phase1Dict = .ok fs.dict)) := by
  unfold p1Finish at h
  dsimp only at h
  split at h
  next hempty =>
    obtain rfl : _ = fs := by simpa using h
    exact ⟨rfl, rfl, rfl, Or.inl ⟨by simpa using hempty, rfl⟩⟩
  next hne =>
    obtain ⟨mPhase1Dict, hpivot, h⟩ := bind_eq_ok.1 h
    split at h
    next phase1Dict =>
      split at h
      · exact absurd h throw_ne_ok
      next row hrow =>
        split at h
        next hzero =>
          obtain ⟨dict, hdict, h⟩ := bind_eq_ok.1 h
          obtain rfl : _ = fs := by simpa using h
          refine ⟨rfl, rfl, rfl, Or.inr ⟨by simpa using hne, phase1Dict, ?_⟩⟩
          rw [TreeMap.getElem?_map] at hrow
          cases hrow' : phase1Dict[objectiveVar]? with
          | none => rw [hrow'] at hrow; cases hrow
          | some row' =>
            rw [hrow'] at hrow
            obtain rfl : _ = row := by simpa using hrow
            exact ⟨row', hpivot, rfl, hzero, hdict⟩
        · split at h
          · simp at h
          · exact absurd h throw_ne_ok
    · simp at h

/-- The ids of a feasible system from phase one. -/
theorem runPhaseOne_ids {fuel : Nat} {rv : TreeSet Var} {cs : List PolyConstraint}
    {fs : FeasibleSystem} (h : runPhaseOne fuel rv cs = .ok (some fs)) :
    fs.slackVars = (p1Std rv cs).2 ∧ fs.objectiveVar = p1ObjectiveVar rv cs fs.artificialVars ∧
      ∃ tableau, runPhaseOne.systemWithArtificialVars (p1Std rv cs).1 (p1MaxVarWithSlackVars rv cs)
        = .ok (tableau, fs.artificialVars) := by
  rw [runPhaseOne_eq] at h
  obtain ⟨⟨tableau, artificialVars⟩, hbuilt, h⟩ := bind_eq_ok.1 h
  obtain ⟨h1, h2, h3, -⟩ := p1Finish_eq_ok_some h
  subst h2
  exact ⟨h1, h3, tableau, hbuilt⟩

/-! ### Fresh ids: slack (pure `mapAccumL`) and artificial (`mapAccumLM` in `Except`) -/

theorem toStandardEquation_fst_ge (n : Var) (c : PolyConstraint) :
    n ≤ (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 := by
  cases c <;> simp [runPhaseOne.systemInStandardForm.toStandardEquation,
    runPhaseOne.systemInStandardForm.withSlackVar]

theorem toStandardEquation_slack_gt (n : Var) (c : PolyConstraint) (s : Var)
    (h : (runPhaseOne.systemInStandardForm.toStandardEquation n c).2.1 = some s) : n < s := by
  cases c <;> simp [runPhaseOne.systemInStandardForm.toStandardEquation,
    runPhaseOne.systemInStandardForm.withSlackVar] at h <;> grind

theorem mem_slackVars_gt (cs : List PolyConstraint) (m : Var) :
    ∀ s ∈ (runPhaseOne.systemInStandardForm cs m).2, m < s := by
  intro s hs
  simp only [runPhaseOne.systemInStandardForm, List.mem_reverse, List.mem_filterMap] at hs
  obtain ⟨eqn, hmem, hsome⟩ := hs
  induction cs generalizing m with
  | nil => simp [mapAccumL] at hmem
  | cons c cs ih =>
    simp only [mapAccumL, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact toStandardEquation_slack_gt m c s hsome
    · exact Nat.lt_of_le_of_lt (toStandardEquation_fst_ge m c) (ih _ hmem)

theorem toTableauRow_eq_ok {n n' : Var} {eqn : Option Var × PolyConstraint}
    {r : Var × Option Var × TableauRow}
    (h : runPhaseOne.systemWithArtificialVars.toTableauRow n eqn = .ok (n', r)) :
    n ≤ n' ∧ ∀ a, r.2.1 = some a → n < a := by
  unfold runPhaseOne.systemWithArtificialVars.toTableauRow at h
  split at h
  next mBasicVar v rhs =>
    split at h
    · simp only [runPhaseOne.systemWithArtificialVars.artificialRow, pure_eq_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    next basicVar =>
      split at h
      · exact absurd h throw_ne_ok
      next coeff hcoeff =>
        split at h
        · simp only [runPhaseOne.systemWithArtificialVars.artificialRow, pure_eq_ok,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp
        · simp only [pure_eq_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp
  · exact absurd h throw_ne_ok
  · exact absurd h throw_ne_ok

theorem mapAccumLM_toTableauRow {eqs : List (Option Var × PolyConstraint)} {m s : Var}
    {rows : List (Var × Option Var × TableauRow)}
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (s, rows)) :
    ∀ r ∈ rows, ∀ a, r.2.1 = some a → m < a := by
  induction eqs generalizing m s rows with
  | nil =>
    simp only [mapAccumLM, pure_eq_ok, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | cons e es ih =>
    simp only [mapAccumLM] at h
    obtain ⟨⟨m', r⟩, hstep, h⟩ := bind_eq_ok.1 h
    obtain ⟨⟨s', rs⟩, hrest, h⟩ := bind_eq_ok.1 h
    simp only [pure_eq_ok, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨hle, hfresh⟩ := toTableauRow_eq_ok hstep
    intro r' hr' a ha
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact hfresh a ha
    · exact Nat.lt_of_le_of_lt hle (ih hrest r' hr' a ha)

theorem mem_artificialVars_gt {eqs : List (Option Var × PolyConstraint)} {m : Var} {t : Tableau}
    {avs : List Var} (h : runPhaseOne.systemWithArtificialVars eqs m = .ok (t, avs)) :
    ∀ a ∈ avs, m < a := by
  unfold runPhaseOne.systemWithArtificialVars at h
  obtain ⟨⟨s, builtRows⟩, hacc, h⟩ := bind_eq_ok.1 h
  simp only [pure_eq_ok, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  intro a ha
  obtain ⟨r, hr, hsome⟩ := List.mem_filterMap.1 ha
  exact mapAccumLM_toTableauRow hacc r hr a hsome

/-! ### `removeArtificialBasics` -/

/-- After `removeBasic`, the artificial variable is not basic. -/
theorem not_mem_of_removeBasic_eq_ok {avSet : TreeSet Var} {d d' : Dict} {a : Var}
    (ha : a ∈ avSet)
    (h : runPhaseOne.removeArtificialBasics.removeBasic avSet d a = .ok d') : a ∉ d' := by
  unfold runPhaseOne.removeArtificialBasics.removeBasic at h
  split at h
  next hnone =>
    obtain rfl : d = d' := by simpa using h
    rw [TreeMap.mem_iff_isSome_getElem?, hnone]; simp
  next row hrow =>
    split at h
    · exact absurd h throw_ne_ok
    · split at h
      next hmin =>
        obtain rfl : _ = d' := by simpa using h
        simp
      next e hmin =>
        rw [TreeMap.minKey?_eq_some_iff_mem_and_forall] at hmin
        have he : e ∉ avSet := ((mem_withoutKeys _ _ _).1 (TreeMap.mem_of_mem_filter hmin.1)).2
        rw [mem_of_pivot_eq_ok h]
        rintro (rfl | ⟨hne, -⟩)
        · exact he ha
        · exact hne rfl

/-- No row of the result mentions an artificial variable. -/
theorem removeArtificialBasics_rows {avs : List Var} {avSet : TreeSet Var} {d d' : Dict}
    (h : runPhaseOne.removeArtificialBasics avs avSet d = .ok d') (k : Var) (row : DictValue)
    (hk : d'[k]? = some row) (a : Var) (ha : a ∈ avSet) : a ∉ row.varMapSum := by
  unfold runPhaseOne.removeArtificialBasics at h
  obtain ⟨mid, -, h⟩ := bind_eq_ok.1 h
  obtain rfl : _ = d' := by simpa using h
  rw [TreeMap.getElem?_map] at hk
  cases hmid : mid[k]? with
  | none => rw [hmid] at hk; cases hk
  | some row' =>
    rw [hmid] at hk
    obtain rfl : _ = row := by simpa using hk
    rw [mem_withoutKeys]
    exact fun h => h.2 ha

/-! ## 6. The pure side -/

theorem mem_ratios {objectiveVar : Var} {dict : Dict} {enteringVar : Var} {q : SimplexNum}
    {b : Var} (h : (q, b) ∈ simplexPivot.ratioTest.ratios objectiveVar dict enteringVar) :
    b ≠ objectiveVar ∧ ∃ row coeff, dict[b]? = some row ∧ row.varMapSum[enteringVar]? = some coeff ∧
      coeff < 0 ∧ row.constant ≥ 0 ∧ q = row.constant / (-coeff) := by
  simp only [simplexPivot.ratioTest.ratios, List.mem_filterMap] at h
  obtain ⟨⟨basicVar, row⟩, hmem, hsome⟩ := h
  rw [TreeMap.mem_toList_iff_getElem?_eq_some] at hmem
  dsimp only at hsome
  split at hsome
  next hne =>
    split at hsome
    next coeff hcoeff =>
      split at hsome
      next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        exact ⟨hne, row, coeff, hmem, hcoeff, hc.1, hc.2, rfl⟩
      · cases hsome
    · cases hsome
  · cases hsome

/-- What the ratio test's answer is: a basic variable other than the objective,
whose row has a negative coefficient at the entering variable. -/
theorem ratioTest_eq_some {objectiveVar : Var} {dict : Dict} {enteringVar b : Var}
    (h : simplexPivot.ratioTest objectiveVar dict enteringVar = some b) :
    b ≠ objectiveVar ∧ ∃ row coeff, dict[b]? = some row ∧ row.varMapSum[enteringVar]? = some coeff ∧
      coeff < 0 ∧ row.constant ≥ 0 := by
  unfold simplexPivot.ratioTest at h
  split at h
  · cases h
  next smallest hmin =>
    cases h
    obtain ⟨hne, row, coeff, h1, h2, h3, h4, -⟩ :=
      mem_ratios (q := smallest.1) (b := smallest.2) (minimumBy_mem _ _ _ hmin)
    exact ⟨hne, row, coeff, h1, h2, h3, h4⟩

/-- So the pivot `simplexPivot` asks for never throws. -/
theorem pivot_ok_of_ratioTest {objectiveVar : Var} {dict : Dict} {enteringVar b : Var}
    (h : simplexPivot.ratioTest objectiveVar dict enteringVar = some b) :
    ∃ d', pivot b enteringVar dict = .ok d' := by
  obtain ⟨-, row, coeff, h1, h2, -, -⟩ := ratioTest_eq_some h
  exact ⟨_, (pivot_eq_ok_iff ..).2 ⟨row, coeff, h1, h2, rfl⟩⟩

theorem mem_displayResults (obj : ObjectiveFunction) (slackVars artificialVars : List Var)
    (objectiveVar : Var) (resultDict : Dict) (m : VarLitMap)
    (h : optimizeFeasibleSystem.displayResults obj slackVars artificialVars objectiveVar resultDict
      = .optimal m) (k : Var) :
    k ∈ m ↔ k ∈ resultDict ∧ k ∉ slackVars ∧ k ∉ artificialVars := by
  simp only [optimizeFeasibleSystem.displayResults, OptimisationOutcome.optimal.injEq] at h
  subst h
  rw [TreeMap.mem_map, mem_withoutKeys, TreeSet.mem_ofList]
  simp

theorem getElem?_displayResults (obj : ObjectiveFunction) (slackVars artificialVars : List Var)
    (objectiveVar : Var) (resultDict : Dict) (m : VarLitMap)
    (h : optimizeFeasibleSystem.displayResults obj slackVars artificialVars objectiveVar resultDict
      = .optimal m) (k : Var) (hk : k ≠ objectiveVar) (hs : k ∉ slackVars)
    (ha : k ∉ artificialVars) : m[k]? = (resultDict[k]?).map (·.constant) := by
  simp only [optimizeFeasibleSystem.displayResults, OptimisationOutcome.optimal.injEq] at h
  subst h
  have hex : k ∉ TreeSet.ofList (slackVars ++ artificialVars) := by
    rw [TreeSet.mem_ofList]; simp [hs, ha]
  rw [TreeMap.getElem?_map, getElem?_withoutKeys]
  simp only [hex, ↓reduceIte]
  cases resultDict[k]? <;> simp [optimizeFeasibleSystem.displayResults.valueOf, hk]

theorem phase2ObjectiveRow_eq (obj : ObjectiveFunction) (d : Dict) :
    optimizeFeasibleSystem.phase2ObjectiveRow obj d =
      (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj).toList.foldr
        (fun p acc => optimizeFeasibleSystem.phase2ObjectiveRow.substitute d p.1 p.2 acc)
        { varMapSum := ∅, constant := 0 } := by
  rw [optimizeFeasibleSystem.phase2ObjectiveRow, TreeMap.foldr_eq_foldr_toList]

theorem mem_signedObjective (obj : ObjectiveFunction) (k : Var) :
    k ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj ↔ k ∈ obj.objective := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective
  split <;> simp

/-- The docstring's claim, constant part: when no objective variable is basic,
the phase-two row has a zero constant. -/
theorem phase2ObjectiveRow_constant (obj : ObjectiveFunction) (d : Dict)
    (h : ∀ k ∈ obj.objective, k ∉ d) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).constant = 0 := by
  rw [phase2ObjectiveRow_eq]
  have hl : ∀ p ∈ (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj).toList,
      d[p.1]? = none := by
    intro p hp
    have hmem : p.1 ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj := by
      rw [TreeMap.mem_iff_isSome_getElem?, TreeMap.mem_toList_iff_getElem?_eq_some.1 hp]; rfl
    have := h p.1 ((mem_signedObjective obj p.1).1 hmem)
    rw [TreeMap.mem_iff_isSome_getElem?] at this
    cases hd : d[p.1]? with
    | none => rfl
    | some _ => rw [hd] at this; exact absurd rfl this
  generalize (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj).toList = l at hl
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldr_cons, optimizeFeasibleSystem.phase2ObjectiveRow.substitute,
      hl p (List.mem_cons_self ..)]
    exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-! Bool predicates written with `Prop` comparisons, and departure 2 (`toList.all`). -/

theorem isContradiction_leq (l : VarLitMapSum) (r : SimplexNum) :
    isContradiction (.leq l r) = true ↔ r < 0 := by
  simp [isContradiction]

theorem isContradiction_eq (l : VarLitMapSum) (r : SimplexNum) :
    isContradiction (.eq l r) = true ↔ r ≠ 0 := by
  simp only [isContradiction, bne_iff_ne, ne_eq]
  exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

theorem isConstantConstraint_iff (c : PolyConstraint) :
    isConstantConstraint c = true ↔ ∀ (k : Var) (v : SimplexNum), c.lhs[k]? = some v → v = 0 := by
  simp only [isConstantConstraint, List.all_eq_true, beq_iff_eq, Prod.forall]
  constructor
  · intro h k v hk
    exact h k v (TreeMap.mem_toList_iff_getElem?_eq_some.2 hk)
  · intro h k v hk
    exact h k v (TreeMap.mem_toList_iff_getElem?_eq_some.1 hk)

/-! `getTransform`: the overlapping alternative and `boundTransforms`. -/

theorem getTransform_fix (n v : Var) (l : SimplexNum) :
    getTransform n v ⟨some l, some l⟩ = ([.fix v l], 0) := by
  simp [getTransform]

theorem boundTransforms_offset (n v : Var) (lo up : Option SimplexNum) :
    (getTransform.boundTransforms n v lo up).2 = 0 ∨ (getTransform.boundTransforms n v lo up).2 = 1 ∨
      (getTransform.boundTransforms n v lo up).2 = 2 := by
  unfold getTransform.boundTransforms
  cases lo with
  | none => simp
  | some l => dsimp only; split <;> simp

theorem getTransform_offset (n v : Var) (dom : VarDomain) :
    (getTransform n v dom).2 = 0 ∨ (getTransform n v dom).2 = 1 ∨ (getTransform n v dom).2 = 2 := by
  unfold getTransform
  split
  · split
    · simp
    · exact boundTransforms_offset ..
  · exact boundTransforms_offset ..

/-- The overlap, spelled out: outside the coincident-bounds case `getTransform`
is `boundTransforms`. `split` hands over the "first pattern did not match"
fact for the second alternative, but it is not needed here. -/
theorem getTransform_of_ne (n v : Var) (dom : VarDomain)
    (h : ∀ l, dom.lowerBound = some l → dom.upperBound ≠ some l) :
    getTransform n v dom = getTransform.boundTransforms n v dom.lowerBound dom.upperBound := by
  unfold getTransform
  split
  next l u hl hu =>
    split
    next heq => subst heq; exact absurd hu (h l hl)
    · rw [hl, hu]
  · rfl

theorem unapplyTransformsToVarMap_nil (m : VarLitMap) : unapplyTransformsToVarMap [] m = m := rfl

theorem unapplyTransformsToVarMap_cons (t : VarTransform) (ts : List VarTransform) (m : VarLitMap) :
    unapplyTransformsToVarMap (t :: ts) m
      = unapplyTransformsToVarMap ts (unapplyTransformToVarMap t m) := rfl

/-! Departure 3 (`List.sum`, a right fold) against the specification's left fold. -/

theorem foldl_add_eq_sum {α} (f : α → SimplexNum) (l : List α) (acc : SimplexNum) :
    l.foldl (fun acc p => acc + f p) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => exact (Rat.add_zero _).symm
  | cons p l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Rat.add_assoc]

/-- `computeObjective` is the specification's objective value. -/
theorem computeObjective_eq (obj : ObjectiveFunction) (m : VarLitMap) :
    computeObjective obj m = obj.value (assignmentOf m) := by
  rw [ObjectiveFunction.value, evalLinear, TreeMap.foldl_eq_foldl_toList, computeObjective]
  have := foldl_add_eq_sum (fun p : Var × SimplexNum => p.2 * assignmentOf m p.1)
    obj.objective.toList 0
  rw [Rat.zero_add] at this
  exact this.symm

/-! ## 7. `solve`, and one field of `Sound` -/

theorem solve_eq_some_iff (fuel : Nat) (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (r : SimplexResult) :
    solve fuel dm objs cs = some r ↔ twoPhaseSimplex fuel dm objs cs = .ok r := by
  unfold solve
  cases twoPhaseSimplex fuel dm objs cs <;> simp [Except.toOption]

/-- `List.mapM` in `Except`: a fact about each step carries over to the whole
`ok` result. (Core has no `Forall₂`; this is the form the proof needs.) -/
theorem map_of_mapM_eq_ok {ε α β γ} {f : α → Except ε β} {g : β → γ} {g' : α → γ}
    (hfg : ∀ x y, f x = .ok y → g y = g' x) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.map g = xs.map g' := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : [] = ys := by simpa using h
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
    obtain ⟨ys', hys, h⟩ := bind_eq_ok.1 h
    obtain rfl : y :: ys' = ys := by simpa using h
    simp [hfg x y hy, ih hys]

theorem optimizeOne_objectiveFunction {fuel : Nat} {originalVars : TreeSet Var}
    {transforms : List VarTransform} {fs : FeasibleSystem}
    {pair : ObjectiveFunction × ObjectiveFunction} {r : ObjectiveResult}
    (h : optimizeAllObjectives.optimizeOne fuel originalVars transforms fs pair = .ok r) :
    r.objectiveFunction = pair.1 := by
  obtain ⟨origObj, transformedObj⟩ := pair
  simp only [optimizeAllObjectives.optimizeOne] at h
  obtain ⟨outcome, -, h⟩ := bind_eq_ok.1 h
  obtain rfl : _ = r := by simpa using h
  rfl

theorem optimizeAllObjectives_objectiveFunctions {fuel : Nat} {originalVars : TreeSet Var}
    {transforms : List VarTransform} {fs : FeasibleSystem}
    {pairs : List (ObjectiveFunction × ObjectiveFunction)} {rs : List ObjectiveResult}
    (h : optimizeAllObjectives fuel originalVars transforms fs pairs = .ok rs) :
    rs.map (·.objectiveFunction) = pairs.map (·.1) :=
  map_of_mapM_eq_ok (fun _ _ => optimizeOne_objectiveFunction) h

theorem length_preprocess_objs (allVars : TreeSet Var) (objs : List ObjectiveFunction)
    (dm : VarDomainMap) (cs : List PolyConstraint) :
    (preprocess allVars objs dm cs).1.length = objs.length := by
  simp [preprocess]

/-- `Sound.objectives` for `solve fuel`: a field of the specification, proved
straight through `twoPhaseSimplex`. -/
theorem solve_objectives (fuel : Nat) (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (result : SimplexResult)
    (h : solve fuel dm objs cs = some result) (hf : result.feasibleSystem.isSome) :
    result.objectiveResults.map (·.objectiveFunction) = objs := by
  rw [solve_eq_some_iff] at h
  unfold twoPhaseSimplex at h
  dsimp only at h
  obtain ⟨mfs, -, h⟩ := bind_eq_ok.1 h
  split at h
  · obtain rfl : _ = result := by simpa using h
    cases hf
  next fs =>
    obtain ⟨rs, hrs, h⟩ := bind_eq_ok.1 h
    obtain rfl : _ = result := by simpa using h
    rw [optimizeAllObjectives_objectiveFunctions hrs]
    exact List.map_fst_zip (Nat.le_of_eq (length_preprocess_objs ..).symm)

/-- An infeasible answer carries no results. -/
theorem solve_infeasible_results (fuel : Nat) (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (result : SimplexResult)
    (h : solve fuel dm objs cs = some result) (hf : result.feasibleSystem = none) :
    result.objectiveResults = [] := by
  rw [solve_eq_some_iff] at h
  unfold twoPhaseSimplex at h
  dsimp only at h
  obtain ⟨mfs, -, h⟩ := bind_eq_ok.1 h
  split at h
  · obtain rfl : _ = result := by simpa using h
    rfl
  next fs =>
    obtain ⟨rs, hrs, h⟩ := bind_eq_ok.1 h
    obtain rfl : _ = result := by simpa using h
    cases hf

/-! ## 8. Two things that are not B's doing but that proof authors will meet -/

-- `omega` does not see through `abbrev Var := Nat` (plan rule 2).
example (n s : Var) (h : n + 1 = s) : n < s := by
  fail_if_success omega
  grind

example (n s : Var) (h : n + 1 = s) : n < s := by
  simp only [Var] at *
  omega

end Review

open Review in
#print axioms simplexPivot_optimal_row
open Review in
#print axioms twoPhaseSimplex_fuel_mono
open Review in
#print axioms pivot_eq_ok_iff
open Review in
#print axioms getElem?_substitute
open Review in
#print axioms runPhaseOne_ids
open Review in
#print axioms runPhaseOne_artificialVars_lt_objectiveVar
open Review in
#print axioms not_mem_of_removeBasic_eq_ok
open Review in
#print axioms mem_artificialVars_gt
open Review in
#print axioms ratioTest_eq_some
open Review in
#print axioms solve_objectives
open Review in
#print axioms computeObjective_eq
#print axioms twoPhaseSimplex
