import Linear

/-!
Planner scratch (proof/phase-one), part 0: the problem predicate, the split of `runPhaseOne`,
and what `Sat`, `WellFormed`, `Feasible` do under `insert`, `erase` and the `withoutKeys` map.

    nix develop -c lake env lean docs/process/proof-phase-one/scratch/Part0.lean

Scratch style. Expected: no errors.
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

/-! ## The problem phase one solves -/

/-- `y` is non-negative at every variable and satisfies every constraint. -/
def NonnegSolution (cs : List PolyConstraint) (y : Assignment) : Prop :=
  (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y

/-- A constraint depends on the assignment only at the keys of its left-hand side. -/
theorem PolyConstraint.holds_congr {c : PolyConstraint} {x y : Assignment}
    (h : ∀ v, v ∈ c.lhs → x v = y v) : c.Holds x ↔ c.Holds y := by
  cases c with
  | leq l r => show evalLinear l x ≤ r ↔ evalLinear l y ≤ r; rw [evalLinear_congr_of_mem l x y h]
  | geq l r => show evalLinear l x ≥ r ↔ evalLinear l y ≥ r; rw [evalLinear_congr_of_mem l x y h]
  | eq l r => show evalLinear l x = r ↔ evalLinear l y = r; rw [evalLinear_congr_of_mem l x y h]

/-- The bridge to a predicate that asks for non-negativity only on some variables (the
transforms branch's `FeasibleNonneg`, with `P := Mentions objs cs`): set the others to 0. -/
theorem exists_nonnegSolution_of_nonneg_on {cs : List PolyConstraint} {y : Assignment}
    (P : Var → Prop) (hkeys : ∀ c ∈ cs, ∀ v, v ∈ c.lhs → P v)
    (hc : ∀ c ∈ cs, c.Holds y) (hn : ∀ v, P v → 0 ≤ y v) :
    ∃ y', NonnegSolution cs y' ∧ ∀ v, P v → y' v = y v := by
  classical
  refine ⟨fun v => if P v then y v else 0, ⟨fun v => ?_, fun c hcm => ?_⟩, fun v hv => ?_⟩
  · by_cases hv : P v
    · simp only [hv, ↓reduceIte]; exact hn v hv
    · simp only [hv, ↓reduceIte]; exact Rat.le_refl
  · refine (PolyConstraint.holds_congr fun v hv => ?_).mpr (hc c hcm)
    simp only [hkeys c hcm v hv, ↓reduceIte]
  · simp only [hv, ↓reduceIte]

/-! ## `runPhaseOne` in two halves -/

/-- Everything `runPhaseOne` computes before it looks at the artificial variables: the start
dictionary without an objective row, the slack and artificial variables, and the id of the
objective variable. -/
def phaseOneStart (reservedVars : TreeSet Var) (unsimplifiedSystem : List PolyConstraint) :
    Except SolverError FeasibleSystem := do
  let system := simplifySystem unsimplifiedSystem
  let variableConstraints := system.filter (fun constraint => !isConstantConstraint constraint)
  let maxVar := (reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0
  let (systemWithSlackVars, slackVars) :=
    runPhaseOne.systemInStandardForm variableConstraints maxVar
  let maxVarWithSlackVars := slackVars.max?.getD maxVar
  let (systemWithBasicVars, artificialVars) ←
    runPhaseOne.systemWithArtificialVars systemWithSlackVars maxVarWithSlackVars
  let finalMaxVar := artificialVars.max?.getD maxVarWithSlackVars
  pure
    { dict := tableauInDictionaryForm systemWithBasicVars
      slackVars := slackVars
      artificialVars := artificialVars
      objectiveVar := finalMaxVar + 1 }

/-- The rest of `runPhaseOne`, from the start state. -/
def phaseOneFinish (fuel : Nat) (start : FeasibleSystem) :
    Except SolverError (Option FeasibleSystem) :=
  if start.artificialVars.isEmpty then pure (some start)
  else do
    let artificialVarSet := Std.TreeSet.ofList start.artificialVars
    let phase1System :=
      start.dict.insert start.objectiveVar
        (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
    let mPhase1Dict ← simplexPivot fuel start.objectiveVar phase1System
    match mPhase1Dict with
    | some phase1Dict =>
      let eliminateArtificialVarsFromPhase1Tableau :=
        phase1Dict.map
          (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet })
      match eliminateArtificialVarsFromPhase1Tableau[start.objectiveVar]? with
      | none => throw (.impossible "findFeasibleSolution: objective row missing after phase one")
      | some row =>
        if row.constant = 0 then
          let dict ←
            runPhaseOne.removeArtificialBasics start.artificialVars artificialVarSet phase1Dict
          pure
            (some
              { dict := dict
                slackVars := start.slackVars
                artificialVars := start.artificialVars
                objectiveVar := start.objectiveVar })
        else if row.constant < 0 then
          pure none
        else
          throw
            (.impossible
              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")
    | none => pure none

/-- `runPhaseOne` is its two halves. -/
theorem runPhaseOne_eq (fuel : Nat) (reservedVars : TreeSet Var)
    (unsimplifiedSystem : List PolyConstraint) :
    runPhaseOne fuel reservedVars unsimplifiedSystem
      = phaseOneStart reservedVars unsimplifiedSystem >>= phaseOneFinish fuel := by
  unfold runPhaseOne phaseOneStart
  dsimp only
  cases runPhaseOne.systemWithArtificialVars _ _ with
  | error e => rfl
  | ok p =>
    obtain ⟨systemWithBasicVars, artificialVars⟩ := p
    rfl

/-! ## `Sat`, `WellFormed`, `Feasible` under `insert`, `erase` and the `withoutKeys` map -/

section Edits

variable {d : Dict} {z v : Var} {row : DictValue} {x : Assignment}

theorem Dict.sat_insert_iff (d : Dict) (v : Var) (row : DictValue) (x : Assignment) :
    Dict.Sat (d.insert v row) x ↔ x v = row.value x ∧ Dict.Sat (d.erase v) x := by
  constructor
  · intro hs
    refine ⟨hs v row TreeMap.getElem?_insert_self, fun w r hw => ?_⟩
    rw [TreeMap.getElem?_erase] at hw
    by_cases hvw : v = w
    · simp [hvw] at hw
    · simp only [compare_eq_iff_eq, hvw, ↓reduceIte] at hw
      exact hs w r (by rw [TreeMap.getElem?_insert]; simp only [compare_eq_iff_eq, hvw, ↓reduceIte, hw])
  · rintro ⟨hv, hs⟩ w r hw
    rw [TreeMap.getElem?_insert] at hw
    by_cases hvw : v = w
    · subst hvw
      simp only [compare_eq_iff_eq, ↓reduceIte, Option.some.injEq] at hw
      rw [← hw]; exact hv
    · simp only [compare_eq_iff_eq, hvw, ↓reduceIte] at hw
      exact hs w r (by rw [TreeMap.getElem?_erase]; simp only [compare_eq_iff_eq, hvw, ↓reduceIte, hw])

theorem Dict.sat_erase_iff (d : Dict) (v : Var) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔ ∀ (w : Var) (r : DictValue), d[w]? = some r → w ≠ v → x w = r.value x := by
  constructor
  · intro hs w r hw hwv
    exact hs w r (by
      rw [TreeMap.getElem?_erase]; simp only [compare_eq_iff_eq, Ne.symm hwv, ↓reduceIte, hw])
  · intro h w r hw
    rw [TreeMap.getElem?_erase] at hw
    by_cases hvw : v = w
    · simp [hvw] at hw
    · simp only [compare_eq_iff_eq, hvw, ↓reduceIte] at hw
      exact h w r hw (Ne.symm hvw)

theorem Dict.Sat.erase (hs : d.Sat x) (v : Var) : Dict.Sat (d.erase v) x :=
  (Dict.sat_erase_iff d v x).mpr fun w r hw _ => hs w r hw

theorem Dict.sat_erase_of_not_mem (hv : v ∉ d) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔ d.Sat x := by
  rw [Dict.sat_erase_iff]
  exact ⟨fun h w r hw => h w r hw fun hwv => hv (hwv ▸ mem_of_getElem?_eq_some hw),
    fun h w r hw _ => h w r hw⟩

theorem Dict.WellFormed.erase (hwf : d.WellFormed) (v : Var) : Dict.WellFormed (d.erase v) := by
  intro w r hw b hb
  rw [TreeMap.getElem?_erase] at hw
  by_cases hvw : v = w
  · simp [hvw] at hw
  · simp only [compare_eq_iff_eq, hvw, ↓reduceIte] at hw
    exact hwf w r hw b (TreeMap.mem_erase.mp hb).2

theorem Dict.Feasible.erase (hf : d.Feasible z) (v : Var) : Dict.Feasible z (d.erase v) := by
  refine ⟨hf.wellFormed.erase v, fun w r hw hwz => ?_⟩
  rw [TreeMap.getElem?_erase] at hw
  by_cases hvw : v = w
  · simp [hvw] at hw
  · simp only [compare_eq_iff_eq, hvw, ↓reduceIte] at hw
    exact hf.constant_nonneg w r hw hwz

/-- Inserting a row: the new row must not mention a basic variable or its own variable, and
no old row may mention the new variable. -/
theorem Dict.WellFormed.insert (hwf : d.WellFormed)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum v = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    Dict.WellFormed (d.insert v row) := by
  intro w r hw b hb
  rw [TreeMap.getElem?_insert] at hw
  have hb' : b = v ∨ b ∈ d := by
    rcases TreeMap.mem_insert.mp hb with h | h
    · exact Or.inl (compare_eq_iff_eq.mp h).symm
    · exact Or.inr h
  by_cases hvw : v = w
  · subst hvw
    simp only [compare_eq_iff_eq, ↓reduceIte, Option.some.injEq] at hw
    rw [← hw]
    rcases hb' with rfl | hb'
    · exact hself
    · exact hrow b hb'
  · simp only [compare_eq_iff_eq, hvw, ↓reduceIte] at hw
    rcases hb' with rfl | hb'
    · exact hold w r hw
    · exact hwf w r hw b hb'

/-- Inserting the objective row keeps `Feasible`: the objective row has no sign condition. -/
theorem Dict.Feasible.insert_objective (hf : d.Feasible z)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum z = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum z = 0) :
    Dict.Feasible z (d.insert z row) := by
  refine ⟨hf.wellFormed.insert hrow hself hold, fun w r hw hwz => ?_⟩
  rw [TreeMap.getElem?_insert] at hw
  simp only [compare_eq_iff_eq, Ne.symm hwz, ↓reduceIte] at hw
  exact hf.constant_nonneg w r hw hwz

/-- The map `removeArtificialBasics` and `runPhaseOne` apply to every row. -/
def stripRows (ks : TreeSet Var) (d : Dict) : Dict :=
  d.map (fun _ row => { row with varMapSum := withoutKeys row.varMapSum ks })

theorem getElem?_stripRows (ks : TreeSet Var) (d : Dict) (v : Var) :
    (stripRows ks d)[v]?
      = d[v]?.map (fun row => { row with varMapSum := withoutKeys row.varMapSum ks }) := by
  rw [stripRows, TreeMap.getElem?_map]

theorem mem_stripRows (ks : TreeSet Var) (d : Dict) (v : Var) : v ∈ stripRows ks d ↔ v ∈ d := by
  rw [stripRows, TreeMap.mem_map]

theorem Dict.WellFormed.stripRows (hwf : d.WellFormed) (ks : TreeSet Var) :
    (Linear.Simplex.stripRows ks d).WellFormed := by
  intro w r hw b hb
  rw [getElem?_stripRows] at hw
  cases hr : d[w]? with
  | none => rw [hr] at hw; cases hw
  | some r0 =>
    rw [hr, Option.map_some, Option.some.injEq] at hw
    rw [← hw, coeff_withoutKeys]
    split
    · rfl
    · exact hwf w r0 hr b ((mem_stripRows ks d b).mp hb)

theorem Dict.Feasible.stripRows (hf : d.Feasible z) (ks : TreeSet Var) :
    (Linear.Simplex.stripRows ks d).Feasible z := by
  refine ⟨hf.wellFormed.stripRows ks, fun w r hw hwz => ?_⟩
  rw [getElem?_stripRows] at hw
  cases hr : d[w]? with
  | none => rw [hr] at hw; cases hw
  | some r0 =>
    rw [hr, Option.map_some, Option.some.injEq] at hw
    rw [← hw]
    exact hf.constant_nonneg w r0 hr hwz

/-- At an assignment that is 0 on the removed keys, stripping changes no equation. -/
theorem sat_stripRows_iff (ks : TreeSet Var) (d : Dict) (x : Assignment)
    (hx : ∀ v ∈ ks, x v = 0) : (stripRows ks d).Sat x ↔ d.Sat x := by
  constructor
  · intro hs w r hw
    have := hs w _ (by rw [getElem?_stripRows, hw, Option.map_some])
    rw [this, DictValue.value, DictValue.value,
      evalLinear_withoutKeys_of_assignment_eq_zero _ _ x hx]
  · intro hs w r hw
    rw [getElem?_stripRows] at hw
    cases hr : d[w]? with
    | none => rw [hr] at hw; cases hw
    | some r0 =>
      rw [hr, Option.map_some, Option.some.injEq] at hw
      rw [← hw, hs w r0 hr, DictValue.value, DictValue.value,
        evalLinear_withoutKeys_of_assignment_eq_zero _ _ x hx]

end Edits

end Linear.Simplex
