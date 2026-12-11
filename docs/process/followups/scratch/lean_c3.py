#!/usr/bin/env python3
"""Solver and proof edits for change 3 (optimizeFeasibleSystem rejects a clashing objective): lean_c3.py <dir>."""
import pathlib, sys
root = pathlib.Path(sys.argv[1])
MSG = ("optimizeFeasibleSystem: The objective mentions a variable id that the feasible system uses for a slack, "
       "artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, "
       "reserving the objective's variables.")
FRESH = "∀ v, v ∈ obj.objective → v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar"
HKEYS = "∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs"
START = "(fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))"
# the same as a hypothesis, broken to fit 100 columns
HFRESH = ("(hfresh : ∀ v, v ∈ obj.objective →\n"
          "      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar)")

def edit(path, pairs):
    p = root / path
    s = p.read_text()
    for old, new in pairs:
        assert s.count(old) == 1, (path, s.count(old), old[:70])
        s = s.replace(old, new)
    p.write_text(s)

def between(path, start, end, new):
    p = root / path
    s = p.read_text()
    assert s.count(start) == 1 and s.count(end) == 1, (path, start[:50], end[:50])
    i, j = s.index(start), s.index(end)
    assert i < j
    p.write_text(s[:i] + new + s[j:])

# ---------------------------------------------------------------- the solver
edit("Linear/Simplex/Solver/TwoPhase.lean", [
('''/-- Optimises a feasible system by performing the second phase of the two-phase
simplex method. Gives `optimal` with the variable values, or `unbounded`. The
variable values do not include the objective value: use `computeObjective` for
that. -/
def optimizeFeasibleSystem (fuel : Nat) (objFunction : ObjectiveFunction)
    (feasibleSystem : FeasibleSystem) : Except SolverError OptimisationOutcome := do
  let mResult ←
    simplexPivot fuel feasibleSystem.objectiveVar
      (feasibleSystem.dict.insert feasibleSystem.objectiveVar
        (optimizeFeasibleSystem.phase2ObjectiveRow objFunction feasibleSystem.dict))
  match mResult with
  | none => pure .unbounded
  | some resultDict =>
    pure
      (optimizeFeasibleSystem.displayResults feasibleSystem.slackVars
        feasibleSystem.artificialVars feasibleSystem.objectiveVar resultDict)
''',
'''/-- The terms of the objective on ids that phase one allocated for its own
slack, artificial and objective variables. Such an id does not name a variable
of the caller's in the feasible system, so an objective that uses one cannot
be optimised over it. `findFeasibleSolutionReserving` keeps the allocated ids
off the objective's variables. -/
def optimizeFeasibleSystem.clashingTerms (objFunction : ObjectiveFunction)
    (slackVars artificialVars : List Var) (objectiveVar : Var) : VarLitMapSum :=
  restrictKeys objFunction.objective
    (Std.TreeSet.ofList (objectiveVar :: slackVars ++ artificialVars))

/-- Optimises a feasible system by performing the second phase of the two-phase
simplex method. Gives `optimal` with the variable values, or `unbounded`. The
variable values do not include the objective value: use `computeObjective` for
that.

Gives an `impossible` error if the objective mentions a slack, artificial or
objective variable id of the feasible system. That happens when a variable of
the objective is in no constraint and phase one did not reserve its id: build
the feasible system with `findFeasibleSolutionReserving`, passing the
objective's variables. -/
def optimizeFeasibleSystem (fuel : Nat) (objFunction : ObjectiveFunction)
    (feasibleSystem : FeasibleSystem) : Except SolverError OptimisationOutcome :=
  if
    !(optimizeFeasibleSystem.clashingTerms objFunction feasibleSystem.slackVars
        feasibleSystem.artificialVars feasibleSystem.objectiveVar).isEmpty
  then
    throw
      (.impossible
        "%s")
  else do
    let mResult ←
      simplexPivot fuel feasibleSystem.objectiveVar
        (feasibleSystem.dict.insert feasibleSystem.objectiveVar
          (optimizeFeasibleSystem.phase2ObjectiveRow objFunction feasibleSystem.dict))
    match mResult with
    | none => pure .unbounded
    | some resultDict =>
      pure
        (optimizeFeasibleSystem.displayResults feasibleSystem.slackVars
          feasibleSystem.artificialVars feasibleSystem.objectiveVar resultDict)
''' % MSG),
('''/-- Finds a feasible solution for the given system of `PolyConstraint`s. No
variable ids are reserved beyond those appearing in the constraints. -/''',
'''/-- Finds a feasible solution for the given system of `PolyConstraint`s. No
variable ids are reserved beyond those appearing in the constraints. To
optimise an objective that may mention a variable outside the constraints, use
`findFeasibleSolutionReserving` instead. -/'''),
])

# ---------------------------------------------------------------- Fuel
edit("Linear/Simplex/Proofs/Fuel.lean", [
('''/-- `optimizeFeasibleSystem` with more fuel refines it with less. Its only use
of the fuel is the one call of `simplexPivot` on the phase-two dictionary. -/''',
'''/-- `optimizeFeasibleSystem` with more fuel refines it with less. The check of
the objective takes no fuel; its only use of the fuel is the one call of
`simplexPivot` on the phase-two dictionary. -/'''),
('''  unfold optimizeFeasibleSystem
  exact Refines.bind (simplexPivot_refines hle _ _) (fun _ => Refines.refl _)

/-- `optimizeAllObjectives.optimizeOne` with more fuel''',
'''  unfold optimizeFeasibleSystem
  split
  · exact Refines.refl _
  · exact Refines.bind (simplexPivot_refines hle _ _) (fun _ => Refines.refl _)

/-- `optimizeAllObjectives.optimizeOne` with more fuel'''),
])

# ---------------------------------------------------------------- PhaseTwo: the start dictionary
P2 = "Linear/Simplex/Proofs/PhaseTwo.lean"
between(P2, '''/-- An objective whose keys are reserved or are keys of a constraint does not
have the objective variable as a key. -/''', '''/-- **From the dictionary to the problem.**''',
'''/-- An objective whose keys are reserved or are keys of a constraint mentions
no id that phase one allocated. This is where `hkeys` meets `Represents.fresh`;
the lemmas below ask for the conclusion, which is also what the check of
`optimizeFeasibleSystem` decides (`isEmpty_clashingTerms_iff`). -/
theorem FeasibleSystem.Represents.fresh_of_keys (h : fs.Represents reserved cs)
    (hkeys : %(HKEYS)s) :
    %(FRESH)s :=
  fun v hv => h.fresh v (hkeys v hv)

/-- **The dictionary phase two starts on is feasible.** It also has its
objective row, by `TreeMap.mem_insert_self`; the two together are what
`simplexPivot_error` asks for. -/
theorem FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
    (h : fs.Represents reserved cs)
    %(HFRESH)s :
    Dict.Feasible fs.objectiveVar
      %(START)s :=
  h.feasible.insert_objective
    (fun b hb => coeff_phase2ObjectiveRow_eq_zero obj
      (fun v row hv => h.feasible.wellFormed v row hv b hb) (Or.inl hb))
    (coeff_phase2ObjectiveRow_eq_zero obj h.coeff_objective_eq_zero
      (Or.inr fun hm => (hfresh _ hm).2.2 rfl))
    h.coeff_objective_eq_zero

''' % dict(HKEYS=HKEYS, FRESH=FRESH, HFRESH=HFRESH, START=START))

edit(P2, [
('''theorem FeasibleSystem.Represents.holds_of_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : %s) {x : Assignment}''' % HKEYS,
'''theorem FeasibleSystem.Represents.holds_of_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    %s
    {x : Assignment}''' % HFRESH),
('''    hz.trans (value_phase2ObjectiveRow_of_sat (h.objectiveVar_not_mem hkeys) hs)⟩''',
'''    hz.trans (value_phase2ObjectiveRow_of_sat (fun hm => (hfresh _ hm).2.2 rfl) hs)⟩'''),
('''theorem FeasibleSystem.Represents.exists_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : %s) {y : Assignment}
    (hy : NonnegSolution cs y) :''' % HKEYS,
'''theorem FeasibleSystem.Represents.exists_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    %s
    {y : Assignment} (hy : NonnegSolution cs y) :''' % HFRESH),
('''  have hz := h.objectiveVar_not_mem hkeys
''', '''  have hz : fs.objectiveVar ∉ obj.objective := fun hm => (hfresh _ hm).2.2 rfl
'''),
('''      obtain ⟨h1, h2, h3⟩ := h.fresh v (hkeys v ((mem_signedObjective obj v).mp hv))
      exact hagree v h1 h2 h3
  -- the point''', '''      obtain ⟨h1, h2, h3⟩ := hfresh v ((mem_signedObjective obj v).mp hv)
      exact hagree v h1 h2 h3
  -- the point'''),
])

# ---------------------------------------------------------------- PhaseTwo: the check, and the function taken apart
between(P2, '''/-! ## `optimizeFeasibleSystem`, taken apart''', '''/-! ## The main theorems''',
'''/-! ## The check of the objective -/

section Check

/-- **What the check of `optimizeFeasibleSystem` decides**: the objective has
no term on a slack variable, an artificial variable or the objective variable
exactly when none of its keys is one of them. This is the only place where
`clashingTerms` is unfolded. -/
theorem isEmpty_clashingTerms_iff (obj : ObjectiveFunction) (slack art : List Var) (z : Var) :
    (optimizeFeasibleSystem.clashingTerms obj slack art z).isEmpty = true ↔
      ∀ v, v ∈ obj.objective → v ∉ slack ∧ v ∉ art ∧ v ≠ z := by
  rw [TreeMap.isEmpty_iff_forall_not_mem]
  refine forall_congr' fun v => ?_
  rw [optimizeFeasibleSystem.clashingTerms, mem_restrictKeys, mem_ofList_iff, List.cons_append,
    List.mem_cons, List.mem_append]
  constructor
  · exact fun hn hv => ⟨fun hs => hn ⟨hv, Or.inr (Or.inl hs)⟩,
      fun ha => hn ⟨hv, Or.inr (Or.inr ha)⟩, fun e => hn ⟨hv, Or.inl e⟩⟩
  · rintro hf ⟨hv, e | hs | ha⟩
    · exact (hf hv).2.2 e
    · exact (hf hv).1 hs
    · exact (hf hv).2.1 ha

end Check

/-! ## `optimizeFeasibleSystem`, taken apart

It is the check of the objective, then one run of `simplexPivot` on the start
dictionary and a `pure`. The first two statements say what it is on each side
of the check, and they are the only place outside `Proofs/Fuel.lean` where it
is unfolded. The four after them say which answer of the run gives which
answer of phase two. -/

section Inversion

variable {fuel : Nat} {obj : ObjectiveFunction} {fs : FeasibleSystem}

/-- When the objective mentions an id that phase one allocated, phase two
reports the "impossible" error, whatever the fuel. -/
theorem optimizeFeasibleSystem_of_not_fresh
    (hn : ¬ ∀ v, v ∈ obj.objective →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) :
    optimizeFeasibleSystem fuel obj fs
      = .error (.impossible
          "%(MSG)s") := by
  have hc : (optimizeFeasibleSystem.clashingTerms obj fs.slackVars fs.artificialVars
      fs.objectiveVar).isEmpty = false :=
    Bool.eq_false_iff.mpr fun he => hn ((isEmpty_clashingTerms_iff _ _ _ _).mp he)
  unfold optimizeFeasibleSystem
  rw [hc]
  rfl

/-- When the objective mentions no id that phase one allocated, phase two is
its one run of `simplexPivot`, displayed. -/
theorem optimizeFeasibleSystem_of_fresh
    %(HFRESH)s :
    optimizeFeasibleSystem fuel obj fs
      = simplexPivot fuel fs.objectiveVar
            (fs.dict.insert fs.objectiveVar
              (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) >>=
        fun mResult =>
          match mResult with
          | none => pure .unbounded
          | some resultDict =>
            pure (optimizeFeasibleSystem.displayResults fs.slackVars fs.artificialVars
              fs.objectiveVar resultDict) := by
  have hc := (isEmpty_clashingTerms_iff _ _ _ _).mpr hfresh
  unfold optimizeFeasibleSystem
  rw [hc]
  rfl

/-- A run of phase two that answers passed the check: the objective mentions
no id that phase one allocated. -/
theorem fresh_of_optimizeFeasibleSystem_eq_ok {o : OptimisationOutcome}
    (h : optimizeFeasibleSystem fuel obj fs = .ok o) :
    %(FRESH)s := by
  refine Classical.byContradiction fun hn => ?_
  rw [optimizeFeasibleSystem_of_not_fresh hn] at h
  cases h

/-- "Unbounded" is the answer `none` of the one run of `simplexPivot`, after
the check. -/
theorem optimizeFeasibleSystem_eq_ok_unbounded :
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded ↔
      (%(FRESH)s) ∧
      simplexPivot fuel fs.objectiveVar
        %(START)s
        = .ok none := by
  constructor
  · intro h
    have hfresh := fresh_of_optimizeFeasibleSystem_eq_ok h
    rw [optimizeFeasibleSystem_of_fresh hfresh] at h
    obtain ⟨r, hr, hrest⟩ := bind_eq_ok.mp h
    cases r with
    | none => exact ⟨hfresh, hr⟩
    | some d' =>
      -- a displayed dictionary is "optimal", never "unbounded"
      obtain ⟨m, hm, -⟩ := exists_displayResults_eq_optimal fs.slackVars fs.artificialVars
        fs.objectiveVar d'
      cases hm.symm.trans (pure_eq_ok.mp hrest)
  · rintro ⟨hfresh, h⟩
    rw [optimizeFeasibleSystem_of_fresh hfresh, h]
    rfl

/-- "Optimal" is the answer `some d'` of the one run of `simplexPivot`,
displayed, after the check. -/
theorem optimizeFeasibleSystem_eq_ok_optimal {m : VarLitMap} :
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) ↔
      (%(FRESH)s) ∧
      ∃ d', simplexPivot fuel fs.objectiveVar
          %(START)s
          = .ok (some d') ∧
        optimizeFeasibleSystem.displayResults fs.slackVars fs.artificialVars fs.objectiveVar d'
          = .optimal m := by
  constructor
  · intro h
    have hfresh := fresh_of_optimizeFeasibleSystem_eq_ok h
    rw [optimizeFeasibleSystem_of_fresh hfresh] at h
    obtain ⟨r, hr, hrest⟩ := bind_eq_ok.mp h
    cases r with
    | none => cases pure_eq_ok.mp hrest
    | some d' => exact ⟨hfresh, d', hr, pure_eq_ok.mp hrest⟩
  · rintro ⟨hfresh, d', hr, hd⟩
    rw [optimizeFeasibleSystem_of_fresh hfresh, hr, ← hd]
    rfl

/-- After the check, phase two answers whenever its one run of `simplexPivot`
answers: it adds no other failure of its own. -/
theorem optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok
    %(HFRESH)s
    {r : Option Dict}
    (h : simplexPivot fuel fs.objectiveVar
      %(START)s
      = .ok r) :
    ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o := by
  rw [optimizeFeasibleSystem_of_fresh hfresh, h]
  cases r with
  | none => exact ⟨_, rfl⟩
  | some d' => exact ⟨_, rfl⟩

/-- After the check, an error of phase two is the error of its one run of
`simplexPivot`. The check is the only "impossible" error of phase two's
own. -/
theorem optimizeFeasibleSystem_eq_error
    %(HFRESH)s
    {err : SolverError} :
    optimizeFeasibleSystem fuel obj fs = .error err ↔
      simplexPivot fuel fs.objectiveVar
        %(START)s
        = .error err := by
  rw [optimizeFeasibleSystem_of_fresh hfresh]
  constructor
  · intro h
    rcases bind_eq_error.mp h with h | ⟨r, -, hr⟩
    · exact h
    · cases r <;> cases hr
  · intro h
    rw [h]
    rfl

end Inversion

''' % dict(FRESH=FRESH, HFRESH=HFRESH, START=START, MSG=MSG))

# ---------------------------------------------------------------- PhaseTwo: the main theorems
edit(P2, [
('''theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs)
    (hkeys : %s) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    NonnegSolution cs (assignmentOf m) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y := by
  obtain ⟨d', hsp, hdisp⟩ := optimizeFeasibleSystem_eq_ok_optimal.mp hrun''' % HKEYS,
'''theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    NonnegSolution cs (assignmentOf m) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y := by
  obtain ⟨hfresh, d', hsp, hdisp⟩ := optimizeFeasibleSystem_eq_ok_optimal.mp hrun'''),
('''    simplexPivot_optimal (h.feasible_insert_phase2ObjectiveRow hkeys) hsp
  obtain ⟨hcs, hz⟩ := h.holds_of_feasiblePoint_phase2 hkeys hpoint''',
'''    simplexPivot_optimal (h.feasible_insert_phase2ObjectiveRow hfresh) hsp
  obtain ⟨hcs, hz⟩ := h.holds_of_feasiblePoint_phase2 hfresh hpoint'''),
('''        obtain ⟨h1, h2, h3⟩ := h.fresh v (hkeys v hv)
        exact hagree v h1 h2 h3
    obtain ⟨x, hx, hxz⟩ := h.exists_feasiblePoint_phase2 hkeys hy''',
'''        obtain ⟨h1, h2, h3⟩ := hfresh v hv
        exact hagree v h1 h2 h3
    obtain ⟨x, hx, hxz⟩ := h.exists_feasiblePoint_phase2 hfresh hy'''),
('''theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hkeys : %s)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound := by
  have hsp := optimizeFeasibleSystem_eq_ok_unbounded.mp hrun
  obtain ⟨y, hy, hlt⟩ := simplexPivot_unbounded (h.feasible_insert_phase2ObjectiveRow hkeys) hsp
    (if isMax obj then bound else -bound)
  obtain ⟨hcs, hz⟩ := h.holds_of_feasiblePoint_phase2 hkeys hy''' % HKEYS,
'''theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound := by
  obtain ⟨hfresh, hsp⟩ := optimizeFeasibleSystem_eq_ok_unbounded.mp hrun
  obtain ⟨y, hy, hlt⟩ := simplexPivot_unbounded (h.feasible_insert_phase2ObjectiveRow hfresh) hsp
    (if isMax obj then bound else -bound)
  obtain ⟨hcs, hz⟩ := h.holds_of_feasiblePoint_phase2 hfresh hy'''),
('''      evalLinear_congr_of_mem _ _ _ fun v hv => ite_eq_right (h.fresh v (hkeys v hv)).2.2''',
'''      evalLinear_congr_of_mem _ _ _ fun v hv => ite_eq_right (hfresh v hv).2.2'''),
('''    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel :=
  simplexPivot_error (h.feasible_insert_phase2ObjectiveRow hkeys) TreeMap.mem_insert_self
    (optimizeFeasibleSystem_eq_error.mp hrun)''',
'''    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel :=
  simplexPivot_error (h.feasible_insert_phase2ObjectiveRow (h.fresh_of_keys hkeys))
    TreeMap.mem_insert_self ((optimizeFeasibleSystem_eq_error (h.fresh_of_keys hkeys)).mp hrun)'''),
('''  ⟨fs.objectiveVar, _, h.feasible_insert_phase2ObjectiveRow hkeys, TreeMap.mem_insert_self,
    fun _ ⟨_, hr⟩ => optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok hr⟩''',
'''  ⟨fs.objectiveVar, _, h.feasible_insert_phase2ObjectiveRow (h.fresh_of_keys hkeys),
    TreeMap.mem_insert_self,
    fun _ ⟨_, hr⟩ => optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok (h.fresh_of_keys hkeys) hr⟩'''),
])

# ---------------------------------------------------------------- Sound
edit("Linear/Simplex/Proofs/Sound.lean", [
('''theorem isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) (hobj : obj ∈ objs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    IsOptimalNonneg objs cs obj (assignmentOf m) := by
  obtain ⟨⟨h0, hcs⟩, hbest⟩ :=
    optimizeFeasibleSystem_optimal h (fun v hv => Or.inl (hkeys v hv)) hrun
''',
'''theorem isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hobj : obj ∈ objs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    IsOptimalNonneg objs cs obj (assignmentOf m) := by
  obtain ⟨⟨h0, hcs⟩, hbest⟩ := optimizeFeasibleSystem_optimal h hrun
'''),
('''theorem isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (objs : List ObjectiveFunction) :
    IsUnboundedNonneg objs cs obj :=
  isUnboundedNonneg_of_forall_exists_nonneg fun bound =>
    let ⟨y, ⟨h0, hcs⟩, hbeat⟩ :=
      optimizeFeasibleSystem_unbounded h (fun v hv => Or.inl (hkeys v hv)) hrun bound
    ⟨y, h0, hcs, hbeat⟩
''',
'''theorem isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (objs : List ObjectiveFunction) :
    IsUnboundedNonneg objs cs obj :=
  isUnboundedNonneg_of_forall_exists_nonneg fun bound =>
    let ⟨y, ⟨h0, hcs⟩, hbeat⟩ := optimizeFeasibleSystem_unbounded h hrun bound
    ⟨y, h0, hcs, hbeat⟩
'''),
('''      (isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok hrep (hres tObj (List.of_mem_zip hpair).2)
        (List.of_mem_zip hpair).2 hout)
''',
'''      (isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok hrep (List.of_mem_zip hpair).2 hout)
'''),
('''      (isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok hrep
        (hres tObj (List.of_mem_zip hpair).2) hout tObjs)''',
'''      (isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok hrep hout tObjs)'''),
# the two fields no longer use what the reserved set holds
('''  obtain ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, hres, hrep, hpair, hout, hpost⟩ :=
    exists_of_mem_objectiveResults h hr
  rw [hm] at hpost''',
'''  obtain ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, -, hrep, hpair, hout, hpost⟩ :=
    exists_of_mem_objectiveResults h hr
  rw [hm] at hpost'''),
('''  obtain ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, hres, hrep, hpair, hout, hpost⟩ :=
    exists_of_mem_objectiveResults h hr
  rw [hu] at hpost''',
'''  obtain ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, -, hrep, hpair, hout, hpost⟩ :=
    exists_of_mem_objectiveResults h hr
  rw [hu] at hpost'''),
])
