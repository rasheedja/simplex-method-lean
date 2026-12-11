#!/usr/bin/env python3
"""Solver and proof edits for change 2 (the result map no longer holds the objective row): lean_c2.py <dir>."""
import pathlib, sys
root = pathlib.Path(sys.argv[1])

def edit(path, pairs):
    p = root / path
    s = p.read_text()
    for old, new in pairs:
        assert s.count(old) == 1, (path, s.count(old), old[:70])
        s = s.replace(old, new)
    p.write_text(s)

# ---------------------------------------------------------------- the solver
p = root / "Linear/Simplex/Solver/TwoPhase.lean"
s = p.read_text()
start = "/-- The objective is optimised negated for a minimisation, so undo that. -/"
end = "/-- The objective, sign-normalised for the direction of optimisation. -/"
assert s.count(start) == 1 and s.count(end) == 1
s = s[:s.index(start)] + '''/-- Reads the basic-variable values off the final dictionary, without the slack
and artificial variables and without the objective row: the map holds variable
values only, and `computeObjective` gives the objective value. -/
def optimizeFeasibleSystem.displayResults (slackVars artificialVars : List Var)
    (objectiveVar : Var) (resultDict : Dict) : OptimisationOutcome :=
  let excludedVars := Std.TreeSet.ofList (objectiveVar :: slackVars ++ artificialVars)
  let originalRows := withoutKeys resultDict excludedVars
  .optimal (originalRows.map (fun _ row => row.constant))

''' + s[s.index(end):]
p.write_text(s)
edit("Linear/Simplex/Solver/TwoPhase.lean", [
('''      (optimizeFeasibleSystem.displayResults objFunction feasibleSystem.slackVars
        feasibleSystem.artificialVars feasibleSystem.objectiveVar resultDict)
''',
'''      (optimizeFeasibleSystem.displayResults feasibleSystem.slackVars
        feasibleSystem.artificialVars feasibleSystem.objectiveVar resultDict)
'''),
('''/-- Optimises a feasible system by performing the second phase of the two-phase
simplex method. Gives `optimal` with the variable values, or `unbounded`. -/''',
'''/-- Optimises a feasible system by performing the second phase of the two-phase
simplex method. Gives `optimal` with the variable values, or `unbounded`. The
variable values do not include the objective value: use `computeObjective` for
that. -/'''),
])

# ---------------------------------------------------------------- the proofs
edit("Linear/Simplex/Proofs/PhaseTwo.lean", [
# --- displayResults
('''/-- **What `displayResults` reports**, read as an assignment off the objective
variable: 0 at a slack or artificial variable, the basic solution of the
dictionary elsewhere. At the objective variable the map holds the objective
value with its sign restored; no statement needs it. This is the only place
where `displayResults` is unfolded. -/
theorem exists_displayResults_eq_optimal (obj : ObjectiveFunction) (slack art : List Var)
    (z : Var) (d : Dict) :
    ∃ m, optimizeFeasibleSystem.displayResults obj slack art z d = .optimal m ∧
      ∀ v, v ≠ z →
        assignmentOf m v = if v ∈ slack ∨ v ∈ art then 0 else d.extend (fun _ => 0) v := by
  refine ⟨_, rfl, fun v hvz => ?_⟩
  rw [assignmentOf_eq_coeff, coeff_eq_getElem?_getD, TreeMap.getElem?_map, getElem?_withoutKeys]
  by_cases hS : v ∈ slack ∨ v ∈ art
  · have hmem : v ∈ (TreeSet.ofList (slack ++ art) : TreeSet Var) :=
      mem_ofList_iff.mpr (List.mem_append.mpr hS)
    rw [ite_eq_left hmem, ite_eq_left hS]
    rfl
  · have hmem : v ∉ (TreeSet.ofList (slack ++ art) : TreeSet Var) :=
      fun hm => hS (List.mem_append.mp (mem_ofList_iff.mp hm))
    rw [ite_eq_right hmem, ite_eq_right hS, Dict.extend_zero]
    cases d[v]? with
    | none => rfl
    | some row =>
      simp only [Option.map_some, optimizeFeasibleSystem.displayResults.valueOf, hvz, ↓reduceIte,
        Option.getD_some]
''',
'''/-- **What `displayResults` reports**, read as an assignment: 0 at the
objective variable and at a slack or artificial variable, the basic solution
of the dictionary elsewhere. This is the only place where `displayResults` is
unfolded. -/
theorem exists_displayResults_eq_optimal (slack art : List Var) (z : Var) (d : Dict) :
    ∃ m, optimizeFeasibleSystem.displayResults slack art z d = .optimal m ∧
      ∀ v, assignmentOf m v
        = if v = z ∨ v ∈ slack ∨ v ∈ art then 0 else d.extend (fun _ => 0) v := by
  refine ⟨_, rfl, fun v => ?_⟩
  rw [assignmentOf_eq_coeff, coeff_eq_getElem?_getD, TreeMap.getElem?_map, getElem?_withoutKeys]
  have hmem : v ∈ (TreeSet.ofList (z :: slack ++ art) : TreeSet Var) ↔
      v = z ∨ v ∈ slack ∨ v ∈ art := by
    rw [mem_ofList_iff, List.cons_append, List.mem_cons, List.mem_append]
  by_cases hS : v = z ∨ v ∈ slack ∨ v ∈ art
  · rw [ite_eq_left (hmem.mpr hS), ite_eq_left hS]
    rfl
  · rw [ite_eq_right (fun hm => hS (hmem.mp hm)), ite_eq_right hS, Dict.extend_zero]
    cases d[v]? <;> rfl
'''),
# --- inversion
('''      obtain ⟨m, hm, -⟩ := exists_displayResults_eq_optimal obj fs.slackVars fs.artificialVars
        fs.objectiveVar d'
      cases hm.symm.trans (pure_eq_ok.mp hrest)''',
'''      obtain ⟨m, hm, -⟩ := exists_displayResults_eq_optimal fs.slackVars fs.artificialVars
        fs.objectiveVar d'
      cases hm.symm.trans (pure_eq_ok.mp hrest)'''),
('''        optimizeFeasibleSystem.displayResults obj fs.slackVars fs.artificialVars fs.objectiveVar d'
          = .optimal m := by''',
'''        optimizeFeasibleSystem.displayResults fs.slackVars fs.artificialVars fs.objectiveVar d'
          = .optimal m := by'''),
# --- optimal
('''/-- **"Optimal" is true.** The reported map, read as an assignment, satisfies
the constraints, is non-negative at every variable but the objective variable,
and is no worse for the objective than every solution of the problem. At the
objective variable the map holds the objective value, which may be negative;
the constraints and the objective do not mention that variable. -/
theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y := by
  obtain ⟨d', hsp, hdisp⟩ := optimizeFeasibleSystem_eq_ok_optimal.mp hrun
  obtain ⟨m', hm', hread⟩ := exists_displayResults_eq_optimal obj fs.slackVars fs.artificialVars
    fs.objectiveVar d'
''',
'''/-- **"Optimal" is true.** The reported map, read as an assignment, is a
solution of the problem, non-negative at every variable, and is no worse for
the objective than every solution of the problem. -/
theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    NonnegSolution cs (assignmentOf m) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y := by
  obtain ⟨d', hsp, hdisp⟩ := optimizeFeasibleSystem_eq_ok_optimal.mp hrun
  obtain ⟨m', hm', hread⟩ := exists_displayResults_eq_optimal fs.slackVars fs.artificialVars
    fs.objectiveVar d'
'''),
('''      assignmentOf m' v = d'.extend (fun _ => 0) v := fun v h1 h2 h3 => by
    rw [hread v h3, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
  refine ⟨fun c hc => ?_, fun v hv => ?_, fun y hy => ?_⟩
  · refine (holds_congr c _ _ fun v hv => ?_).mpr (hcs c hc)
    obtain ⟨h1, h2, h3⟩ := h.fresh v (Or.inr ⟨c, hc, hv⟩)
    exact hagree v h1 h2 h3
  · rw [hread v hv]
    split
    · exact Rat.le_refl
    · exact hpoint.nonneg hv
  · have hvalm''',
'''      assignmentOf m' v = d'.extend (fun _ => 0) v := fun v h1 h2 h3 => by
    rw [hread v, ite_eq_right (not_or.mpr ⟨h3, not_or.mpr ⟨h1, h2⟩⟩)]
  refine ⟨⟨fun v => ?_, fun c hc => ?_⟩, fun y hy => ?_⟩
  · rw [hread v]
    split
    · exact Rat.le_refl
    · next hv => exact hpoint.nonneg fun e => hv (Or.inl e)
  · refine (holds_congr c _ _ fun v hv => ?_).mpr (hcs c hc)
    obtain ⟨h1, h2, h3⟩ := h.fresh v (Or.inr ⟨c, hc, hv⟩)
    exact hagree v h1 h2 h3
  · have hvalm'''),
])

edit("Linear/Simplex/Proofs/Sound.lean", [
('''/-- Phase two's "optimal": the reported point is optimal for the transformed
problem. Every objective of the list has to have reserved keys, so that none
mentions the objective variable, at which the reported point may be
negative. -/
theorem isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hres : ∀ o ∈ objs, ∀ v, v ∈ o.objective → v ∈ reserved) (hobj : obj ∈ objs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    IsOptimalNonneg objs cs obj (assignmentOf m) := by
  obtain ⟨hcs, h0, hbest⟩ :=
    optimizeFeasibleSystem_optimal h (fun v hv => Or.inl (hres obj hobj v hv)) hrun
  -- the problem does not mention the objective variable
  have hz : ¬ Mentions objs cs fs.objectiveVar := by
    rintro (⟨o, ho, hv⟩ | hc)
    · exact (h.fresh _ (Or.inl (hres o ho _ hv))).2.2 rfl
    · exact (h.fresh _ (Or.inr hc)).2.2 rfl
  exact isOptimalNonneg_of_forall_nonneg hobj (feasibleNonneg_of_nonneg_of_ne hz hcs h0)
    fun y' h0' hcs' => hbest y' ⟨h0', hcs'⟩
''',
'''/-- Phase two's "optimal": the reported point is optimal for the transformed
problem, whatever the other objectives. -/
theorem isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) (hobj : obj ∈ objs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    IsOptimalNonneg objs cs obj (assignmentOf m) := by
  obtain ⟨⟨h0, hcs⟩, hbest⟩ :=
    optimizeFeasibleSystem_optimal h (fun v hv => Or.inl (hkeys v hv)) hrun
  exact isOptimalNonneg_of_forall_nonneg hobj (feasibleNonneg_of_nonneg hcs h0)
    fun y' h0' hcs' => hbest y' ⟨h0', hcs'⟩
'''),
('''      (isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok hrep hres (List.of_mem_zip hpair).2 hout)
''',
'''      (isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok hrep (hres tObj (List.of_mem_zip hpair).2)
        (List.of_mem_zip hpair).2 hout)
'''),
])

edit("Linear/Simplex/Proofs/Nonneg.lean", [
('''/-- From "everywhere but `z`" to "on the mentioned variables": the map a phase
reports also holds the objective variable `z`, whose value may be negative and
which the problem does not mention. -/
theorem feasibleNonneg_of_nonneg_of_ne {z : Var} (hz : ¬ Mentions objs cs z)
    (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var) : FeasibleNonneg objs cs y :=
  ⟨hcs, fun var hvar => h0 var (fun e => hz (e ▸ hvar))⟩

''', ''),
])
