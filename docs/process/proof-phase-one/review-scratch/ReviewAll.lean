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

/-! # Part 1: the interface, the objective row, the verdict, `removeArtificialBasics` -/

namespace Linear.Simplex

open Std

/-! ## The two predicates -/

/-- What the first half of `runPhaseOne` establishes about its start state. -/
structure IsPhaseOneStart (reserved : TreeSet Var) (cs : List PolyConstraint)
    (start : FeasibleSystem) : Prop where
  feasible : Dict.Feasible start.objectiveVar start.dict
  objective_not_mem : start.objectiveVar ∉ start.dict
  objective_not_key : ∀ (v : Var) (row : DictValue), start.dict[v]? = some row →
    coeff row.varMapSum start.objectiveVar = 0
  artificial_mem : ∀ a ∈ start.artificialVars, a ∈ start.dict
  objective_not_artificial : start.objectiveVar ∉ start.artificialVars
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ start.slackVars ∧ v ∉ start.artificialVars ∧ v ≠ start.objectiveVar
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, start.dict.Sat x ∧ (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) ∧
      (∀ a ∈ start.artificialVars, x a = 0) ∧
      ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar → x v = y v
  restrict : ∀ x, start.dict.Sat x → (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) →
    (∀ a ∈ start.artificialVars, x a = 0) → ∀ c ∈ cs, c.Holds x

/-- What phase one promises about the `FeasibleSystem` it returns. -/
structure FeasibleSystem.Represents (fs : FeasibleSystem) (reserved : TreeSet Var)
    (cs : List PolyConstraint) : Prop where
  feasible : Dict.Feasible fs.objectiveVar fs.dict
  objective_not_key : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    coeff row.varMapSum fs.objectiveVar = 0
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar
  artificial_not_mem : ∀ a ∈ fs.artificialVars, a ∉ fs.dict
  artificial_not_key : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    ∀ a ∈ fs.artificialVars, a ∉ row.varMapSum
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
      ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v
  restrict : ∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
    ∀ c ∈ cs, c.Holds x

/-- A represented system has a non-negative solution: the basic solution of the dictionary
without its objective row. -/
theorem FeasibleSystem.Represents.exists_nonnegSolution {fs : FeasibleSystem}
    {reserved : TreeSet Var} {cs : List PolyConstraint} (h : fs.Represents reserved cs) :
    ∃ y, NonnegSolution cs y := by
  have hf : Dict.Feasible fs.objectiveVar (fs.dict.erase fs.objectiveVar) := h.feasible.erase _
  have hp := hf.feasiblePoint_extend_zero
  refine ⟨_, ⟨fun v => ?_, h.restrict _ hp⟩⟩
  by_cases hv : v = fs.objectiveVar
  · rw [hv, Dict.extend_of_not_mem _ _ (by
      intro hm; exact absurd (TreeMap.mem_erase.mp hm).1 (by simp))]
    exact Rat.le_refl
  · exact hp.nonneg hv

/-! ## Changing an assignment at one variable that no row reads -/

theorem DictValue.value_update_of_coeff_eq_zero (row : DictValue) (x : Assignment) (w : Var)
    (a : SimplexNum) (h : coeff row.varMapSum w = 0) :
    row.value (fun v => if v = w then a else x v) = row.value x := by
  rw [DictValue.value_update, h, Rat.zero_mul, Rat.add_zero]

/-- Setting the objective variable to the value of a row, in a dictionary that does not have
it and does not read it: a solution of the dictionary with that row inserted. -/
theorem Dict.sat_insert_update {d : Dict} {z : Var} {row : DictValue} {x : Assignment}
    (hz : z ∉ d) (hkey : ∀ (v : Var) (r : DictValue), d[v]? = some r → coeff r.varMapSum z = 0)
    (hself : coeff row.varMapSum z = 0) (hs : d.Sat x) :
    Dict.Sat (d.insert z row) (fun v => if v = z then row.value x else x v) := by
  rw [Dict.sat_insert_iff, Dict.sat_erase_of_not_mem hz]
  refine ⟨?_, fun w r hw => ?_⟩
  · rw [DictValue.value_update_of_coeff_eq_zero row x z _ hself]
    simp only [↓reduceIte]
  · have hwz : w ≠ z := fun h => hz (h ▸ mem_of_getElem?_eq_some hw)
    rw [DictValue.value_update_of_coeff_eq_zero r x z _ (hkey w r hw)]
    simp only [hwz, ↓reduceIte]
    exact hs w r hw

/-! ## The phase-one objective row -/

section ObjectiveRow

variable {d : Dict} {arts : List Var}

/-- The rows `createArtificialObjectiveRow` adds up: the rows of the artificial variables. -/
theorem mem_toList_restrictKeys_ofList {p : Var × DictValue} :
    p ∈ (restrictKeys d (TreeSet.ofList arts)).toList ↔ d[p.1]? = some p.2 ∧ p.1 ∈ arts := by
  rw [TreeMap.mem_toList_iff_getElem?_eq_some, getElem?_restrictKeys]
  by_cases h : p.1 ∈ arts
  · have : p.1 ∈ (TreeSet.ofList arts : TreeSet Var) := by
      rw [TreeSet.mem_ofList]; exact List.contains_iff_mem.mpr h
    simp [this, h]
  · have : p.1 ∉ (TreeSet.ofList arts : TreeSet Var) := by
      rw [TreeSet.mem_ofList]; exact fun hc => h (List.contains_iff_mem.mp hc)
    simp [this, h]

theorem mem_ofList_iff {a : Var} : a ∈ (TreeSet.ofList arts : TreeSet Var) ↔ a ∈ arts := by
  rw [TreeSet.mem_ofList]; exact List.contains_iff_mem

/-- **The value of the phase-one objective row**: at every solution of the dictionary, minus
the sum of the artificial variables. It needs every artificial variable to be basic, so that
no row mentions one (`WellFormed`). -/
theorem value_createArtificialObjectiveRow (hwf : d.WellFormed) (hmem : ∀ a ∈ arts, a ∈ d)
    {x : Assignment} (hs : d.Sat x) :
    (runPhaseOne.createArtificialObjectiveRow d arts).value x
      = -((restrictKeys d (TreeSet.ofList arts)).toList.map (fun p => x p.1)).sum := by
  simp only [runPhaseOne.createArtificialObjectiveRow, DictValue.value, evalLinear_foldVarLitMap,
    List.map_map]
  rw [← sum_map_add, ← sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hrow, -⟩ := mem_toList_restrictKeys_ofList.mp hp
  have hstrip : evalLinear (withoutKeys p.2.varMapSum (TreeSet.ofList arts)) x
      = evalLinear p.2.varMapSum x :=
    evalLinear_withoutKeys_of_coeff_eq_zero _ _ x fun v hv =>
      hwf p.1 p.2 hrow v (hmem v (mem_ofList_iff.mp hv))
  have := hs p.1 p.2 hrow
  simp only [Function.comp_apply, evalLinear_map_neg, hstrip]
  rw [this, DictValue.value]
  grind

/-- The objective row has coefficient 0 wherever every row of the dictionary has. -/
theorem coeff_createArtificialObjectiveRow_eq_zero {v : Var}
    (h : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    coeff (runPhaseOne.createArtificialObjectiveRow d arts).varMapSum v = 0 := by
  simp only [runPhaseOne.createArtificialObjectiveRow, coeff_foldVarLitMap, List.map_map]
  apply sum_map_eq_zero
  intro p hp
  obtain ⟨hrow, -⟩ := mem_toList_restrictKeys_ofList.mp hp
  simp only [Function.comp_apply]
  rw [coeff_map _ (fun c => -c) (by grind), coeff_withoutKeys]
  split
  · grind
  · rw [h p.1 p.2 hrow]; grind

end ObjectiveRow

/-! ## The start dictionary with its objective row -/

section Start

variable {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem}

/-- The dictionary `simplexPivot` is started on in phase one. -/
abbrev phase1System (start : FeasibleSystem) : Dict :=
  start.dict.insert start.objectiveVar
    (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)

theorem IsPhaseOneStart.artRow_coeff_objective (h : IsPhaseOneStart reserved cs start) :
    coeff (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).varMapSum
      start.objectiveVar = 0 :=
  coeff_createArtificialObjectiveRow_eq_zero h.objective_not_key

theorem IsPhaseOneStart.feasible_phase1System (h : IsPhaseOneStart reserved cs start) :
    (phase1System start).Feasible start.objectiveVar :=
  h.feasible.insert_objective
    (fun b hb => coeff_createArtificialObjectiveRow_eq_zero fun w r hw =>
      h.feasible.wellFormed w r hw b hb)
    h.artRow_coeff_objective h.objective_not_key

theorem IsPhaseOneStart.sat_phase1System_iff (h : IsPhaseOneStart reserved cs start) (x : Assignment) :
    (phase1System start).Sat x ↔
      x start.objectiveVar
          = (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).value x ∧
        start.dict.Sat x := by
  rw [phase1System, Dict.sat_insert_iff, Dict.sat_erase_of_not_mem h.objective_not_mem]

/-- **At every solution of the start dictionary, the objective variable is minus the sum of
the artificial variables.** -/
theorem IsPhaseOneStart.objective_eq (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hs : (phase1System start).Sat x) :
    x start.objectiveVar
      = -((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
          (fun p => x p.1)).sum := by
  obtain ⟨hz, hs0⟩ := (h.sat_phase1System_iff x).mp hs
  rw [hz, value_createArtificialObjectiveRow h.feasible.wellFormed h.artificial_mem hs0]

/-- At a feasible point the sum of the artificial variables is non-negative. -/
theorem IsPhaseOneStart.sum_nonneg (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hn : ∀ v, v ≠ start.objectiveVar → 0 ≤ x v) :
    0 ≤ ((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
          (fun p => x p.1)).sum :=
  sum_map_nonneg _ _ fun p hp =>
    hn p.1 fun hz => h.objective_not_artificial (hz ▸ (mem_toList_restrictKeys_ofList.mp hp).2)

/-- A feasible point of the start dictionary has objective value at most 0. -/
theorem IsPhaseOneStart.objective_nonpos (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hx : (phase1System start).FeasiblePoint start.objectiveVar x) : x start.objectiveVar ≤ 0 := by
  have h1 := h.objective_eq hx.sat
  have h2 := h.sum_nonneg fun v hv => hx.nonneg hv
  grind

/-- With objective value 0, every artificial variable is 0. -/
theorem IsPhaseOneStart.artificial_eq_zero (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hx : (phase1System start).FeasiblePoint start.objectiveVar x)
    (hzero : x start.objectiveVar = 0) : ∀ a ∈ start.artificialVars, x a = 0 := by
  have hsum : ((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
      (fun p => x p.1)).sum = 0 := by
    have := h.objective_eq hx.sat
    grind
  have hall := (sum_map_eq_zero_iff_of_nonneg _ _ fun p hp =>
    hx.nonneg fun hz => h.objective_not_artificial
      (hz ▸ (mem_toList_restrictKeys_ofList.mp hp).2)).mp hsum
  intro a ha
  obtain ⟨row, hrow⟩ : ∃ row, start.dict[a]? = some row := by
    have := h.artificial_mem a ha
    rw [TreeMap.mem_iff_isSome_getElem?] at this
    exact Option.isSome_iff_exists.mp this
  exact hall (a, row) (mem_toList_restrictKeys_ofList.mpr ⟨hrow, ha⟩)

/-- With every artificial variable at 0, the objective value is 0. -/
theorem IsPhaseOneStart.objective_eq_zero (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hs : (phase1System start).Sat x) (hart : ∀ a ∈ start.artificialVars, x a = 0) :
    x start.objectiveVar = 0 := by
  rw [h.objective_eq hs, sum_map_eq_zero _ _ fun p hp =>
    hart p.1 (mem_toList_restrictKeys_ofList.mp hp).2]
  grind

/-- A non-negative solution of the constraints, as a feasible point of the start dictionary
with every artificial variable at 0. -/
theorem IsPhaseOneStart.exists_feasiblePoint (h : IsPhaseOneStart reserved cs start) {y : Assignment}
    (hy : NonnegSolution cs y) :
    ∃ x, (phase1System start).FeasiblePoint start.objectiveVar x ∧
      (∀ a ∈ start.artificialVars, x a = 0) ∧
      ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar →
        x v = y v := by
  obtain ⟨x, hs, hn, hart, hagree⟩ := h.extend y hy
  refine ⟨fun v => if v = start.objectiveVar then
      (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).value x
    else x v, ⟨?_, fun v hv => ?_⟩, fun a ha => ?_, fun v h1 h2 h3 => ?_⟩
  · exact Dict.sat_insert_update h.objective_not_mem h.objective_not_key h.artRow_coeff_objective hs
  · simp only [hv, ↓reduceIte]; exact hn v hv
  · have : a ≠ start.objectiveVar := fun e => h.objective_not_artificial (e ▸ ha)
    simp only [this, ↓reduceIte]; exact hart a ha
  · simp only [h3, ↓reduceIte]; exact hagree v h1 h2 h3

end Start

/-! ## `foldlM`: an invariant and a goal per element

`foldlM_eq_ok_of_forall` of the library carries an invariant and shows the fold answers. The
fold of `removeBasic` also has a goal per element ("this variable is no longer basic") that a
step reaches for its own element and keeps for the others, and both the reaching and the
keeping need the invariant. This is the introduction form with both. -/

theorem foldlM_eq_ok_of_forall_mem {ε α β : Type} {f : β → α → Except ε β} (P : β → Prop)
    (Q : α → β → Prop) {xs : List α} {b : β} (h0 : P b)
    (hstep : ∀ b x, x ∈ xs → P b →
      ∃ b', f b x = .ok b' ∧ P b' ∧ Q x b' ∧ ∀ y ∈ xs, Q y b → Q y b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r ∧ ∀ x ∈ xs, Q x r := by
  suffices H : ∀ (ys : List α) (b : β), (∀ y ∈ ys, y ∈ xs) → P b →
      ∃ r, ys.foldlM f b = .ok r ∧ P r ∧ (∀ x ∈ ys, Q x r) ∧ ∀ y ∈ xs, Q y b → Q y r by
    obtain ⟨r, hr, hP, hQ, -⟩ := H xs b (fun _ h => h) h0
    exact ⟨r, hr, hP, hQ⟩
  intro ys
  induction ys with
  | nil => exact fun b _ hP => ⟨b, rfl, hP, fun _ h => (nomatch h), fun _ _ h => h⟩
  | cons y ys ih =>
    intro b hys hP
    obtain ⟨b₁, hb₁, hP₁, hQ₁, hkeep₁⟩ := hstep b y (hys y List.mem_cons_self) hP
    obtain ⟨r, hr, hPr, hQr, hkeepr⟩ := ih b₁ (fun w hw => hys w (List.mem_cons_of_mem _ hw)) hP₁
    refine ⟨r, foldlM_cons_eq_ok.mpr ⟨b₁, hb₁, hr⟩, hPr, fun x hx => ?_,
      fun w hw hq => hkeepr w hw (hkeep₁ w hw hq)⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hkeepr x (hys x List.mem_cons_self) hQ₁
    · exact hQr x hx

/-- The lemma deferred from the fuel review (`docs/process/proof-fuel/review-round1.md`,
finding 1): a goal per element through a successful `foldlM`, with no invariant. Proved here
for the record; the route of this plan uses the lemma above instead. -/
theorem foldlM_eq_ok_forall_mem {ε α β : Type} {f : β → α → Except ε β} (Q : α → β → Prop)
    {xs : List α} {b r : β} (h : xs.foldlM f b = .ok r)
    (hreach : ∀ b x b', x ∈ xs → f b x = .ok b' → Q x b')
    (hkeep : ∀ b x b' y, x ∈ xs → y ∈ xs → Q y b → f b x = .ok b' → Q y b') :
    ∀ x ∈ xs, Q x r := by
  suffices H : ∀ (ys : List α) (b : β), (∀ y ∈ ys, y ∈ xs) → ys.foldlM f b = .ok r →
      ∀ x, x ∈ xs → (Q x b ∨ x ∈ ys) → Q x r by
    exact fun x hx => H xs b (fun _ hy => hy) h x hx (Or.inr hx)
  intro ys
  induction ys with
  | nil =>
    intro b _ hfold x _ hx
    rw [foldlM_nil_eq_ok.mp hfold] at hx
    rcases hx with hx | hx
    · exact hx
    · cases hx
  | cons y ys ih =>
    intro b hsub hfold x hx hq
    obtain ⟨b', hb', hrest⟩ := foldlM_cons_eq_ok.mp hfold
    have hy : y ∈ xs := hsub y List.mem_cons_self
    refine ih b' (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) hrest x hx ?_
    rcases hq with hq | hq
    · exact Or.inl (hkeep b y b' x hy hx hq hb')
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl (hreach b x b' hy hb')
      · exact Or.inr hq

/-! ## `removeBasic` -/

section RemoveBasic

variable {z : Var} {arts : List Var}

/-- The selection of `removeBasic` found a variable: it is not artificial, and it is a key of
the row with a nonzero coefficient. -/
theorem removeBasic_select_some {row : VarLitMapSum} {S : TreeSet Var} {e : Var}
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = some e) :
    e ∉ S ∧ ∃ c, row[e]? = some c ∧ c ≠ 0 := by
  obtain ⟨c, hc, hp⟩ := minKey?_filter_eq_some _ _ e h
  rw [getElem?_withoutKeys] at hc
  by_cases he : e ∈ S
  · simp only [he, ↓reduceIte] at hc; cases hc
  · simp only [he, ↓reduceIte] at hc
    exact ⟨he, c, hc, by simpa only [bne_iff_ne, ne_eq] using hp⟩

/-- The selection found nothing: the row is 0 wherever the artificial variables are 0. -/
theorem removeBasic_select_none {row : VarLitMapSum} {S : TreeSet Var} {x : Assignment}
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = none)
    (hx : ∀ v ∈ S, x v = 0) : evalLinear row x = 0 := by
  rw [← evalLinear_withoutKeys_of_assignment_eq_zero row S x hx]
  apply evalLinear_eq_zero_of_coeff
  intro v
  have := coeff_eq_zero_of_minKey?_filter_eq_none _ _ h v
  simp only [bne_iff_ne, ne_eq] at this
  exact Classical.byContradiction fun h => h (this h)

/-- The invariant of the fold of `removeBasic` over the artificial variables, relative to the
dictionary `d₀` the fold starts from. -/
structure RemoveInv (z : Var) (arts : List Var) (d₀ d : Dict) : Prop where
  feasible : d.Feasible z
  objective_mem : z ∈ d
  sat_iff : ∀ x, (∀ a ∈ arts, x a = 0) → (d.Sat x ↔ d₀.Sat x)
  constant_eq_zero : ∀ a ∈ arts, ∀ row, d[a]? = some row → row.constant = 0

/-- **One step of the fold.** From a state that satisfies the invariant, `removeBasic` on an
artificial variable does not throw, keeps the invariant, leaves that variable non-basic, and
makes no artificial variable basic. -/
theorem removeBasic_step {d₀ d : Dict} {a : Var} (hz : z ∉ arts) (ha : a ∈ arts)
    (hinv : RemoveInv z arts d₀ d) :
    ∃ d', runPhaseOne.removeArtificialBasics.removeBasic (TreeSet.ofList arts) d a = .ok d' ∧
      RemoveInv z arts d₀ d' ∧ a ∉ d' ∧ ∀ b ∈ arts, b ∉ d → b ∉ d' := by
  have haz : a ≠ z := fun e => hz (e ▸ ha)
  unfold runPhaseOne.removeArtificialBasics.removeBasic
  cases hrow : d[a]? with
  | none =>
    exact ⟨d, rfl, hinv, not_mem_of_getElem?_eq_none hrow, fun _ _ hb => hb⟩
  | some row =>
    have hconst : row.constant = 0 := hinv.constant_eq_zero a ha row hrow
    dsimp only
    rw [ite_eq_right (by rw [hconst]; exact fun h => h rfl)]
    cases hsel : ((withoutKeys row.varMapSum (TreeSet.ofList arts)).filter
        (fun _ coeff => coeff != 0)).minKey? with
    | none =>
      refine ⟨d.erase a, rfl, ⟨hinv.feasible.erase a, ?_, fun x hx => ?_, fun b hb r hr => ?_⟩,
        ?_, fun b _ hb hb' => hb (TreeMap.mem_erase.mp hb').2⟩
      · exact TreeMap.mem_erase.mpr ⟨by simpa using haz, hinv.objective_mem⟩
      · rw [← hinv.sat_iff x hx]
        refine ⟨fun hs w r hw => ?_, fun hs => hs.erase a⟩
        by_cases hwa : w = a
        · subst hwa
          rw [hrow] at hw
          cases hw
          rw [hx w ha, DictValue.value, hconst,
            removeBasic_select_none hsel fun v hv => hx v (mem_ofList_iff.mp hv)]
          grind
        · exact (Dict.sat_erase_iff d a x).mp hs w r hw hwa
      · rw [TreeMap.getElem?_erase] at hr
        by_cases hab : a = b
        · simp [hab] at hr
        · simp only [compare_eq_iff_eq, hab, ↓reduceIte] at hr
          exact hinv.constant_eq_zero b hb r hr
      · exact fun hm => absurd (TreeMap.mem_erase.mp hm).1 (by simp)
    | some e =>
      obtain ⟨heS, c, hc, hc0⟩ := removeBasic_select_some hsel
      have heart : e ∉ arts := fun h => heS (mem_ofList_iff.mpr h)
      have hpiv := pivot_eq_ok hrow hc
      refine ⟨_, hpiv, ⟨pivot_feasible_of_constant_eq_zero hinv.feasible hrow hc hconst hpiv, ?_,
        fun x hx => ?_, fun b hb r hr => ?_⟩, ?_, fun b hb hbd hbd' => ?_⟩
      · exact (mem_of_pivot_eq_ok hpiv z).mpr (Or.inr ⟨hinv.objective_mem, Ne.symm haz⟩)
      · rw [pivot_sat_iff_of_wellFormed hinv.feasible.wellFormed hrow hc hc0 hpiv x]
        exact hinv.sat_iff x hx
      · rw [getElem?_updatedRows_eq_some_iff] at hr
        rcases hr with ⟨hbe, -⟩ | ⟨-, -, r₀, hr₀, rfl⟩
        · exact absurd (hbe ▸ hb) heart
        · rw [substitute_constant, pivotEnteringRow_constant, hinv.constant_eq_zero b hb r₀ hr₀,
            hconst, Rat.div_def, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
      · intro hm
        rcases (mem_updatedRows a e d _ a).mp hm with h | ⟨-, h⟩
        · exact heart (h ▸ ha)
        · exact h rfl
      · rcases (mem_updatedRows a e d _ b).mp hbd' with h | ⟨h, -⟩
        · exact heart (h ▸ hb)
        · exact hbd h

/-- **The fold.** From a state that satisfies the invariant, the fold of `removeBasic` over the
artificial variables answers, keeps the invariant, and leaves no artificial variable basic. -/
theorem foldlM_removeBasic {d₀ d : Dict} (hz : z ∉ arts) (hinv : RemoveInv z arts d₀ d) :
    ∃ d', arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic (TreeSet.ofList arts)) d
        = .ok d' ∧ RemoveInv z arts d₀ d' ∧ ∀ a ∈ arts, a ∉ d' :=
  foldlM_eq_ok_of_forall_mem (RemoveInv z arts d₀) (fun a s => a ∉ s) hinv fun _ _ ha hb =>
    removeBasic_step hz ha hb

end RemoveBasic

end Linear.Simplex

/-! # Part 2: the second half of `runPhaseOne`, from the interface -/

namespace Linear.Simplex

open Std

section Finish

variable {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem} {fuel : Nat}

/-- No artificial variables: the start state is the result. -/
theorem IsPhaseOneStart.represents_of_isEmpty (h : IsPhaseOneStart reserved cs start)
    (he : start.artificialVars.isEmpty = true) : start.Represents reserved cs := by
  have hnil : start.artificialVars = [] := List.isEmpty_iff.mp he
  refine ⟨h.feasible, h.objective_not_key, h.fresh, fun a ha => ?_, fun v row _ a ha => ?_,
    fun y hy => ?_, fun x hx => ?_⟩
  · rw [hnil] at ha; cases ha
  · rw [hnil] at ha; cases ha
  · obtain ⟨x, hs, hn, -, hagree⟩ := h.extend y hy
    exact ⟨x, ⟨hs.erase _, hn⟩, hagree⟩
  · refine h.restrict x ((Dict.sat_erase_of_not_mem h.objective_not_mem x).mp hx.sat)
      (fun v hv => hx.nonneg hv) fun a ha => ?_
    rw [hnil] at ha; cases ha

/-- **The verdict of phase one**, read off the constant of the objective row of the dictionary
`simplexPivot` returned. -/
theorem IsPhaseOneStart.verdict (h : IsPhaseOneStart reserved cs start) {d₂ : Dict}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok (some d₂)) :
    ∃ rowz, d₂[start.objectiveVar]? = some rowz ∧
      (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧ rowz.constant ≤ 0 ∧
      (rowz.constant < 0 → ∀ y, ¬ NonnegSolution cs y) ∧
      (rowz.constant = 0 → RemoveInv start.objectiveVar start.artificialVars d₂ d₂) := by
  obtain ⟨rowz, hz, hf, hsat, hpoint, hval, hbound⟩ :=
    simplexPivot_optimal h.feasible_phase1System hrun
  refine ⟨rowz, hz, hsat, hval ▸ h.objective_nonpos hpoint, fun hneg y hy => ?_, fun hzero => ?_⟩
  · obtain ⟨x, hx, hart, -⟩ := h.exists_feasiblePoint hy
    have h0 := h.objective_eq_zero hx.sat hart
    have hb := hbound x hx
    grind
  · refine ⟨hf, mem_of_getElem?_eq_some hz, fun _ _ => Iff.rfl, fun a ha row hrow => ?_⟩
    rw [← d₂.extend_zero_of_getElem?_eq_some hrow]
    exact h.artificial_eq_zero hpoint (hval.trans hzero) a ha

/-- **Phase one cannot be unbounded.** -/
theorem IsPhaseOneStart.not_unbounded (h : IsPhaseOneStart reserved cs start)
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok none) : False := by
  obtain ⟨x, hx, hlt⟩ := simplexPivot_unbounded h.feasible_phase1System hrun 0
  exact absurd (h.objective_nonpos hx) (Rat.not_le.mpr hlt)

/-- **The returned system**, after `removeArtificialBasics`: the fold's last state with the
artificial keys stripped from its rows. -/
theorem IsPhaseOneStart.represents_of_removeInv (h : IsPhaseOneStart reserved cs start) {d₂ d₃ : Dict}
    (hsat₂ : ∀ x, d₂.Sat x ↔ (phase1System start).Sat x)
    (hinv : RemoveInv start.objectiveVar start.artificialVars d₂ d₃)
    (hnot : ∀ a ∈ start.artificialVars, a ∉ d₃) :
    FeasibleSystem.Represents
      { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
        slackVars := start.slackVars
        artificialVars := start.artificialVars
        objectiveVar := start.objectiveVar } reserved cs := by
  have hS : ∀ {x : Assignment}, (∀ a ∈ start.artificialVars, x a = 0) →
      ∀ v ∈ (TreeSet.ofList start.artificialVars : TreeSet Var), x v = 0 :=
    fun hx v hv => hx v (mem_ofList_iff.mp hv)
  refine ⟨hinv.feasible.stripRows _, fun v row hrow => ?_, h.fresh, fun a ha hm => ?_,
    fun v row hrow a ha hm => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · exact (hinv.feasible.stripRows _).wellFormed v row hrow _
      ((mem_stripRows _ _ _).mpr hinv.objective_mem)
  · exact hnot a ha ((mem_stripRows _ _ _).mp hm)
  · dsimp only at hrow
    rw [getElem?_stripRows] at hrow
    cases hr : d₃[v]? with
    | none => rw [hr] at hrow; cases hrow
    | some r₀ =>
      rw [hr, Option.map_some, Option.some.injEq] at hrow
      rw [← hrow] at hm
      exact ((mem_withoutKeys _ _ _).mp hm).2 (mem_ofList_iff.mpr ha)
  · obtain ⟨x, hx, hart, hagree⟩ := h.exists_feasiblePoint hy
    refine ⟨x, ⟨Dict.Sat.erase ?_ _, fun v hv => hx.nonneg hv⟩, hagree⟩
    exact (sat_stripRows_iff _ _ x (hS hart)).mpr
      ((hinv.sat_iff x hart).mpr ((hsat₂ x).mpr hx.sat))
  · -- set the artificial variables to 0 and the objective variable to the value of its row
    dsimp only at hx
    obtain ⟨rz, hrz⟩ : ∃ rz, d₃[start.objectiveVar]? = some rz := by
      have := hinv.objective_mem
      rw [TreeMap.mem_iff_isSome_getElem?] at this
      exact Option.isSome_iff_exists.mp this
    let x₀ : Assignment := fun v => if v ∈ start.artificialVars then 0 else x v
    let x₁ : Assignment := fun v => if v = start.objectiveVar then rz.value x₀ else x₀ v
    have hart₀ : ∀ a ∈ start.artificialVars, x₀ a = 0 := fun a ha => by
      simp only [x₀, ha, ↓reduceIte]
    have hart₁ : ∀ a ∈ start.artificialVars, x₁ a = 0 := fun a ha => by
      have : a ≠ start.objectiveVar := fun e => h.objective_not_artificial (e ▸ ha)
      simp only [x₁, this, ↓reduceIte]
      exact hart₀ a ha
    have hs₃ : d₃.Sat x₁ := by
      intro w r hw
      have hcz : coeff r.varMapSum start.objectiveVar = 0 :=
        hinv.feasible.wellFormed w r hw _ hinv.objective_mem
      rw [show x₁ = (fun v => if v = start.objectiveVar then rz.value x₀ else x₀ v) from rfl,
        DictValue.value_update_of_coeff_eq_zero r x₀ _ _ hcz]
      by_cases hwz : w = start.objectiveVar
      · subst hwz
        rw [hrz] at hw
        cases hw
        simp only [↓reduceIte]
      · have hwart : w ∉ start.artificialVars := fun hm =>
          hnot w hm (mem_of_getElem?_eq_some hw)
        simp only [hwz, ↓reduceIte, x₀, hwart]
        have hrow : ((stripRows (TreeSet.ofList start.artificialVars) d₃).erase
            start.objectiveVar)[w]?
            = some { r with varMapSum := withoutKeys r.varMapSum (TreeSet.ofList start.artificialVars) } := by
          rw [TreeMap.getElem?_erase, getElem?_stripRows, hw]
          simp only [compare_eq_iff_eq, Ne.symm hwz, ↓reduceIte, Option.map_some]
        rw [hx.sat w _ hrow, DictValue.value, DictValue.value]
        dsimp only
        rw [← evalLinear_withoutKeys_of_assignment_eq_zero r.varMapSum _ x₀ (hS hart₀)]
        congr 1
        apply evalLinear_congr
        intro v hv
        rw [coeff_withoutKeys] at hv
        have hvS : v ∉ (TreeSet.ofList start.artificialVars : TreeSet Var) := fun hm => by
          simp only [hm, ↓reduceIte] at hv; exact hv rfl
        have : v ∉ start.artificialVars := fun hm => hvS (mem_ofList_iff.mpr hm)
        simp [x₀, this]
    have hs₀ : start.dict.Sat x₁ :=
      ((h.sat_phase1System_iff x₁).mp ((hsat₂ x₁).mp ((hinv.sat_iff x₁ hart₁).mp hs₃))).2
    have hnn : ∀ v, v ≠ start.objectiveVar → 0 ≤ x₁ v := fun v hv => by
      simp only [x₁, hv, ↓reduceIte, x₀]
      split
      · exact Rat.le_refl
      · exact hx.nonneg hv
    intro c hc
    refine (PolyConstraint.holds_congr fun v hv => ?_).mp (h.restrict x₁ hs₀ hnn hart₁ c hc)
    obtain ⟨-, hvart, hvz⟩ := h.fresh v (Or.inr ⟨c, hc, hv⟩)
    simp only [x₁, hvz, ↓reduceIte, x₀, hvart]

/-! ### `phaseOneFinish`, evaluated -/

/-- `removeArtificialBasics` is the fold followed by the strip. -/
theorem removeArtificialBasics_eq (arts : List Var) (S : TreeSet Var) (d : Dict) :
    runPhaseOne.removeArtificialBasics arts S d
      = arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic S) d >>=
          fun w => pure (stripRows S w) := rfl

/-- `phaseOneFinish` when `simplexPivot` answered with a dictionary whose objective row is
known: the three branches on the constant of that row. -/
theorem phaseOneFinish_of_some (hne : start.artificialVars.isEmpty = false) {d₂ : Dict}
    {rowz : DictValue}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok (some d₂))
    (hz : d₂[start.objectiveVar]? = some rowz) :
    phaseOneFinish fuel start
      = if rowz.constant = 0 then
          runPhaseOne.removeArtificialBasics start.artificialVars
              (TreeSet.ofList start.artificialVars) d₂ >>= fun dict =>
            pure (some { dict := dict, slackVars := start.slackVars,
                         artificialVars := start.artificialVars,
                         objectiveVar := start.objectiveVar })
        else if rowz.constant < 0 then pure none
        else throw (.impossible
          "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)") := by
  unfold phaseOneFinish
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [show start.dict.insert start.objectiveVar
      (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
      = phase1System start from rfl, hrun, ok_bind]
  simp only [TreeMap.getElem?_map, hz, Option.map_some]

/-- A successful second half that answers "feasible", taken apart: either there were no
artificial variables and the start state is returned, or `simplexPivot` and the fold of
`removeBasic` answered and the last state is returned with the artificial keys stripped. -/
theorem phaseOneFinish_eq_some (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    (start.artificialVars = [] ∧ fs = start) ∨
      (start.artificialVars ≠ [] ∧ ∃ d₂ d₃,
        (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧
        RemoveInv start.objectiveVar start.artificialVars d₂ d₃ ∧
        (∀ a ∈ start.artificialVars, a ∉ d₃) ∧
        fs = { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
               slackVars := start.slackVars
               artificialVars := start.artificialVars
               objectiveVar := start.objectiveVar }) := by
  cases he : start.artificialVars.isEmpty with
  | true =>
    unfold phaseOneFinish at hrun
    simp only [he, ↓reduceIte, pure_eq_ok, Option.some.injEq] at hrun
    exact Or.inl ⟨List.isEmpty_iff.mp he, hrun.symm⟩
  | false =>
    have hne : start.artificialVars ≠ [] := fun hnil => by
      rw [hnil] at he; cases he
    cases hsp : simplexPivot fuel start.objectiveVar (phase1System start) with
    | error e =>
      unfold phaseOneFinish at hrun
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hrun
      rw [show start.dict.insert start.objectiveVar
          (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
          = phase1System start from rfl, hsp] at hrun
      cases hrun
    | ok m =>
      cases m with
      | none =>
        unfold phaseOneFinish at hrun
        simp only [he, Bool.false_eq_true, ↓reduceIte] at hrun
        rw [show start.dict.insert start.objectiveVar
            (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
            = phase1System start from rfl, hsp] at hrun
        cases hrun
      | some d₂ =>
        obtain ⟨rowz, hz, hsat₂, hle, -, hzero⟩ := h.verdict hsp
        rw [phaseOneFinish_of_some he hsp hz] at hrun
        by_cases hc : rowz.constant = 0
        · rw [ite_eq_left hc, removeArtificialBasics_eq] at hrun
          obtain ⟨d₃, hd₃, hinv, hnot⟩ := foldlM_removeBasic h.objective_not_artificial (hzero hc)
          rw [hd₃, ok_bind, pure_eq, ok_bind] at hrun
          simp only [pure_eq_ok, Option.some.injEq] at hrun
          exact Or.inr ⟨hne, d₂, d₃, hsat₂, hinv, hnot, hrun.symm⟩
        · rw [ite_eq_right hc] at hrun
          split at hrun
          · cases hrun
          · cases hrun

/-- **Feasible.** -/
theorem phaseOneFinish_some (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) : fs.Represents reserved cs := by
  rcases phaseOneFinish_eq_some h hrun with ⟨hnil, rfl⟩ | ⟨-, d₂, d₃, hsat₂, hinv, hnot, rfl⟩
  · exact h.represents_of_isEmpty (List.isEmpty_iff.mpr hnil)
  · exact h.represents_of_removeInv hsat₂ hinv hnot

/-- **The row of the objective variable in the returned dictionary**: there is one exactly when
there are artificial variables. -/
theorem phaseOneFinish_objective_mem_iff (h : IsPhaseOneStart reserved cs start)
    {fs : FeasibleSystem} (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] := by
  rcases phaseOneFinish_eq_some h hrun with ⟨hnil, rfl⟩ | ⟨hne, d₂, d₃, -, hinv, -, rfl⟩
  · exact ⟨fun hm => absurd hm h.objective_not_mem, fun hne => absurd hnil hne⟩
  · exact ⟨fun _ => hne, fun _ => (mem_stripRows _ _ _).mpr hinv.objective_mem⟩

/-- **Infeasible.** -/
theorem phaseOneFinish_none (h : IsPhaseOneStart reserved cs start)
    (hrun : phaseOneFinish fuel start = .ok none) (y : Assignment) : ¬ NonnegSolution cs y := by
  cases he : start.artificialVars.isEmpty with
  | true =>
    unfold phaseOneFinish at hrun
    simp only [he, ↓reduceIte] at hrun
    cases hrun
  | false =>
    cases hsp : simplexPivot fuel start.objectiveVar (phase1System start) with
    | error e =>
      unfold phaseOneFinish at hrun
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hrun
      rw [show start.dict.insert start.objectiveVar
          (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
          = phase1System start from rfl, hsp] at hrun
      cases hrun
    | ok m =>
      cases m with
      | none => exact (h.not_unbounded hsp).elim
      | some d₂ =>
        obtain ⟨rowz, hz, hsat₂, hle, hneg, hzero⟩ := h.verdict hsp
        rw [phaseOneFinish_of_some he hsp hz] at hrun
        by_cases hc : rowz.constant = 0
        · rw [ite_eq_left hc, removeArtificialBasics_eq] at hrun
          obtain ⟨d₃, hd₃, -, -⟩ := foldlM_removeBasic h.objective_not_artificial (hzero hc)
          rw [hd₃, ok_bind, pure_eq, ok_bind] at hrun
          cases hrun
        · exact hneg (Rat.lt_of_le_of_ne hle hc) y

/-- **Errors.** The second half of phase one reports no "impossible" error. -/
theorem phaseOneFinish_error (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) : err = .outOfFuel := by
  cases he : start.artificialVars.isEmpty with
  | true =>
    unfold phaseOneFinish at hrun
    simp only [he, ↓reduceIte] at hrun
    cases hrun
  | false =>
    cases hsp : simplexPivot fuel start.objectiveVar (phase1System start) with
    | error e =>
      unfold phaseOneFinish at hrun
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hrun
      rw [show start.dict.insert start.objectiveVar
          (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
          = phase1System start from rfl, hsp] at hrun
      cases hrun
      exact simplexPivot_error h.feasible_phase1System TreeMap.mem_insert_self hsp
    | ok m =>
      cases m with
      | none => exact (h.not_unbounded hsp).elim
      | some d₂ =>
        obtain ⟨rowz, hz, hsat₂, hle, hneg, hzero⟩ := h.verdict hsp
        rw [phaseOneFinish_of_some he hsp hz] at hrun
        by_cases hc : rowz.constant = 0
        · rw [ite_eq_left hc, removeArtificialBasics_eq] at hrun
          obtain ⟨d₃, hd₃, -, -⟩ := foldlM_removeBasic h.objective_not_artificial (hzero hc)
          rw [hd₃, ok_bind, pure_eq, ok_bind] at hrun
          cases hrun
        · rw [ite_eq_right hc, ite_eq_left (Rat.lt_of_le_of_ne hle hc)] at hrun
          cases hrun

end Finish

/-! ## The whole of phase one, given the first half

`SimplifyFacts` is what `proof/simplify-system` proves (its plan, Revision 2). `StartFacts` is
Part A of this plan, proved in the next part of the scratch. Both are hypotheses here, so that
this file checks the route from them to the three main theorems. -/

/-- The three statements of `proof/simplify-system` this branch uses. -/
structure SimplifyFacts : Prop where
  not_holds_of_contradictingConstantConstraints_ne_nil :
    ∀ {constraints : List PolyConstraint}, contradictingConstantConstraints constraints ≠ [] →
      ∀ x : Assignment, ¬ ∀ c ∈ constraints, c.Holds x
  variableConstraints_holds_iff :
    ∀ {constraints : List PolyConstraint}, contradictingConstantConstraints constraints = [] →
      ∀ x : Assignment,
        (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
          ↔ (∀ c ∈ constraints, c.Holds x)
  mem_lhs_of_mem_variableConstraints :
    ∀ {constraints : List PolyConstraint} {c : PolyConstraint} {v : Var},
      c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c) → v ∈ c.lhs →
      ∃ c' ∈ constraints, v ∈ c'.lhs

/-- Part A: the first half of `runPhaseOne` answers, and its answer is a start state. -/
structure StartFacts : Prop where
  exists_ok : ∀ (reserved : TreeSet Var) (cs : List PolyConstraint),
    ∃ start, phaseOneStart reserved cs = .ok start
  spec : ∀ {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem},
    contradictingConstantConstraints cs = [] → phaseOneStart reserved cs = .ok start →
    IsPhaseOneStart reserved cs start

section Whole

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}

theorem runPhaseOne_some (A : StartFacts) (hcs : contradictingConstantConstraints cs = [])
    {fs : FeasibleSystem} (h : runPhaseOne fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs := by
  rw [runPhaseOne_eq] at h
  obtain ⟨start, hstart, hfin⟩ := bind_eq_ok.mp h
  exact phaseOneFinish_some (A.spec hcs hstart) hfin

theorem runPhaseOne_none (A : StartFacts) (hcs : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reserved cs = .ok none) (y : Assignment) : ¬ NonnegSolution cs y := by
  rw [runPhaseOne_eq] at h
  obtain ⟨start, hstart, hfin⟩ := bind_eq_ok.mp h
  exact phaseOneFinish_none (A.spec hcs hstart) hfin y

theorem runPhaseOne_error (A : StartFacts) (hcs : contradictingConstantConstraints cs = [])
    {err : SolverError} (h : runPhaseOne fuel reserved cs = .error err) : err = .outOfFuel := by
  rw [runPhaseOne_eq] at h
  obtain ⟨start, hstart⟩ := A.exists_ok reserved cs
  rw [hstart, ok_bind] at h
  exact phaseOneFinish_error (A.spec hcs hstart) h

/-- `findFeasibleSolutionReserving`, by cases on the constant contradictions. -/
theorem findFeasibleSolutionReserving_eq_of_nil (hcs : contradictingConstantConstraints cs = []) :
    findFeasibleSolutionReserving fuel reserved cs = runPhaseOne fuel reserved cs := by
  unfold findFeasibleSolutionReserving
  rw [hcs]

theorem findFeasibleSolutionReserving_eq_of_ne_nil
    (hcs : contradictingConstantConstraints cs ≠ []) :
    findFeasibleSolutionReserving fuel reserved cs = .ok none := by
  unfold findFeasibleSolutionReserving
  split
  · rfl
  · rename_i h; exact absurd h hcs

/-- **Main theorem 1: "infeasible" is true.** -/
theorem findFeasibleSolutionReserving_none (S : SimplifyFacts) (A : StartFacts)
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · rw [findFeasibleSolutionReserving_eq_of_nil hcs] at h
    exact runPhaseOne_none A hcs h y
  · exact fun hy => S.not_holds_of_contradictingConstantConstraints_ne_nil hcs y hy.2

/-- **Main theorem 2: "feasible" comes with a represented system.** -/
theorem findFeasibleSolutionReserving_some (A : StartFacts) {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · rw [findFeasibleSolutionReserving_eq_of_nil hcs] at h
    exact runPhaseOne_some A hcs h
  · rw [findFeasibleSolutionReserving_eq_of_ne_nil hcs] at h
    cases h

/-- The row of the objective variable in the returned dictionary. -/
theorem findFeasibleSolutionReserving_objective_mem_iff (A : StartFacts) {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · rw [findFeasibleSolutionReserving_eq_of_nil hcs, runPhaseOne_eq] at h
    obtain ⟨start, hstart, hfin⟩ := bind_eq_ok.mp h
    exact phaseOneFinish_objective_mem_iff (A.spec hcs hstart) hfin
  · rw [findFeasibleSolutionReserving_eq_of_ne_nil hcs] at h
    cases h

/-- **Main theorem 3: the only error of phase one is running out of fuel.** -/
theorem findFeasibleSolutionReserving_error (A : StartFacts) {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · rw [findFeasibleSolutionReserving_eq_of_nil hcs] at h
    exact runPhaseOne_error A hcs h
  · rw [findFeasibleSolutionReserving_eq_of_ne_nil hcs] at h
    cases h

end Whole

end Linear.Simplex

/-! # Part 3: the first half of `runPhaseOne`, one constraint at a time -/

namespace Linear.Simplex

open Std

/-! ## One constraint to one equation: `toStandardEquation` -/

section StandardEquation

/-- `e` is the equation `toStandardEquation` makes of `c` from some state. -/
def IsStd (c : PolyConstraint) (e : Option Var × PolyConstraint) : Prop :=
  ∃ k, e = (runPhaseOne.systemInStandardForm.toStandardEquation k c).2

/-- The three cases of `toStandardEquation`. -/
theorem toStandardEquation_cases (k : Var) (c : PolyConstraint) :
    (∃ v r, c = .eq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c = (k, (none, .eq v r))) ∨
    (∃ v r, c = .leq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) 1) r))) ∨
    (∃ v r, c = .geq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) (-1)) r))) := by
  cases c with
  | leq v r => exact Or.inr (Or.inl ⟨v, r, rfl, rfl⟩)
  | geq v r => exact Or.inr (Or.inr ⟨v, r, rfl, rfl⟩)
  | eq v r => exact Or.inl ⟨v, r, rfl, rfl⟩

/-- The state goes up by at most one, and a slack variable is the new state. -/
theorem toStandardEquation_state (k : Var) (c : PolyConstraint) :
    k ≤ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 ∧
      ∀ s, (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some s →
        s = k + 1 ∧ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 = k + 1 := by
  rcases toStandardEquation_cases k c with ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ <;>
    rw [h] <;> simp

/-- A standard equation is an equation, with keys those of the constraint and its slack
variable, whose coefficient is 1 or -1. -/
theorem IsStd.shape {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    e.2 = .eq e.2.lhs e.2.rhs ∧ (∀ w, w ∈ e.2.lhs → w ∈ c.lhs ∨ e.1 = some w) ∧
      ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases toStandardEquation_cases k c with ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ <;>
    rw [h]
  · exact ⟨rfl, fun w hw => Or.inl hw, fun s hs => nomatch hs⟩
  · refine ⟨rfl, fun w hw => ?_, fun s hs => ?_⟩
    · simp only [PolyConstraint.lhs, TreeMap.mem_insert, compare_eq_iff_eq] at hw ⊢
      rcases hw with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl h
    · cases hs
      exact ⟨1, TreeMap.getElem?_insert_self, by decide⟩
  · refine ⟨rfl, fun w hw => ?_, fun s hs => ?_⟩
    · simp only [PolyConstraint.lhs, TreeMap.mem_insert, compare_eq_iff_eq] at hw ⊢
      rcases hw with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl h
    · cases hs
      exact ⟨-1, TreeMap.getElem?_insert_self, by decide⟩

/-- From the equation back to the constraint: the equation with a non-negative slack variable
that the constraint does not mention gives the constraint. -/
theorem IsStd.holds_of_holds {c : PolyConstraint} {e : Option Var × PolyConstraint}
    (h : IsStd c e) {x : Assignment} (he : e.2.Holds x)
    (hs : ∀ s, e.1 = some s → s ∉ c.lhs ∧ 0 ≤ x s) : c.Holds x := by
  obtain ⟨k, rfl⟩ := h
  rcases toStandardEquation_cases k c with ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ <;>
    rw [h] at he hs
  · exact he
  · obtain ⟨hfresh, hnn⟩ := hs (k + 1) rfl
    simp only [PolyConstraint.Holds, PolyConstraint.lhs] at he hfresh ⊢
    rw [evalLinear_insert_of_not_mem _ _ _ _ hfresh] at he
    grind
  · obtain ⟨hfresh, hnn⟩ := hs (k + 1) rfl
    simp only [PolyConstraint.Holds, PolyConstraint.lhs] at he hfresh ⊢
    rw [evalLinear_insert_of_not_mem _ _ _ _ hfresh] at he
    grind

/-- From the constraint to the equation: there is a non-negative value for the slack variable
that makes the equation hold. -/
theorem toStandardEquation_holds (k : Var) (c : PolyConstraint) {y : Assignment}
    (hc : c.Holds y) (hfresh : k + 1 ∉ c.lhs) :
    ∃ t, 0 ≤ t ∧
      (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.2.Holds
        (fun w => if (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some w
          then t else y w) := by
  rcases toStandardEquation_cases k c with ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ <;>
    rw [h]
  · exact ⟨0, Rat.le_refl, by simpa using hc⟩
  · simp only [PolyConstraint.Holds, PolyConstraint.lhs] at hc hfresh
    refine ⟨r - evalLinear v y, by grind, ?_⟩
    simp only [PolyConstraint.Holds, Option.some.injEq]
    rw [evalLinear_insert_of_not_mem _ _ _ _ hfresh,
      show (fun w => if k + 1 = w then r - evalLinear v y else y w)
        = (fun w => if w = k + 1 then r - evalLinear v y else y w) from by
          funext w; by_cases hw : w = k + 1 <;> simp [hw, eq_comm],
      evalLinear_update_of_not_mem _ _ _ _ hfresh]
    simp only [↓reduceIte]
    grind
  · simp only [PolyConstraint.Holds, PolyConstraint.lhs] at hc hfresh
    refine ⟨evalLinear v y - r, by grind, ?_⟩
    simp only [PolyConstraint.Holds, Option.some.injEq]
    rw [evalLinear_insert_of_not_mem _ _ _ _ hfresh,
      show (fun w => if k + 1 = w then evalLinear v y - r else y w)
        = (fun w => if w = k + 1 then evalLinear v y - r else y w) from by
          funext w; by_cases hw : w = k + 1 <;> simp [hw, eq_comm],
      evalLinear_update_of_not_mem _ _ _ _ hfresh]
    simp only [↓reduceIte]
    grind

end StandardEquation

/-! ## One equation to one tableau row: `toTableauRow` -/

section TableauRow

/-- An equation `toTableauRow` accepts: an `eq`, whose slack variable (if any) is a key of
its left-hand side with a nonzero coefficient. -/
def WellShaped (e : Option Var × PolyConstraint) : Prop :=
  e.2 = .eq e.2.lhs e.2.rhs ∧ ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0

theorem IsStd.wellShaped {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    WellShaped e :=
  ⟨h.shape.1, h.shape.2.2⟩

/-- The artificial coefficient: 1 when the right-hand side is non-negative, -1 otherwise. -/
abbrev artCoeff (r : SimplexNum) : SimplexNum := if r ≥ 0 then 1 else -1

/-- The two outcomes of `toTableauRow` on a well-shaped equation: the row keeps its slack
variable as basic, or gets an artificial variable with the next id. -/
theorem toTableauRow_cases (m : Var) {e : Option Var × PolyConstraint} (he : WellShaped e) :
    (∃ b κ, e.1 = some b ∧ e.2.lhs[b]? = some κ ∧ κ ≠ 0 ∧
        ¬(e.2.rhs ≠ 0 ∧ signum κ ≠ signum e.2.rhs) ∧
        runPhaseOne.systemWithArtificialVars.toTableauRow m e
          = .ok (m, (b, none, { lhs := e.2.lhs, rhs := e.2.rhs }))) ∨
      runPhaseOne.systemWithArtificialVars.toTableauRow m e
        = .ok (m + 1, (m + 1, some (m + 1),
            { lhs := e.2.lhs.insert (m + 1) (artCoeff e.2.rhs), rhs := e.2.rhs })) := by
  obtain ⟨ms, q⟩ := e
  obtain ⟨hq, hs⟩ := he
  cases q with
  | leq l r => cases hq
  | geq l r => cases hq
  | eq l r =>
    cases ms with
    | none => exact Or.inr rfl
    | some b =>
      obtain ⟨κ, hκ, hκ0⟩ := hs b rfl
      have hκ' : l[b]? = some κ := hκ
      by_cases hcond : r ≠ 0 ∧ signum κ ≠ signum r
      · right
        show (match l[b]? with
          | none => _
          | some basicVarCoeff => _) = _
        rw [hκ']
        dsimp only
        rw [ite_eq_left hcond]
        rfl
      · left
        refine ⟨b, κ, rfl, hκ, hκ0, hcond, ?_⟩
        show (match l[b]? with
          | none => _
          | some basicVarCoeff => _) = _
        rw [hκ']
        dsimp only
        rw [ite_eq_right hcond]
        rfl

/-- `t` is the row `toTableauRow` makes of `e` from state `m`, with next state `m'`. -/
def IsRow (m m' : Var) (e : Option Var × PolyConstraint) (t : Var × Option Var × TableauRow) :
    Prop :=
  WellShaped e ∧ runPhaseOne.systemWithArtificialVars.toTableauRow m e = .ok (m', t)

/-- What a row made by `toTableauRow` looks like. -/
theorem IsRow.facts {m m' : Var} {e : Option Var × PolyConstraint}
    {t : Var × Option Var × TableauRow} (h : IsRow m m' e t) :
    m ≤ m' ∧ t.2.2.rhs = e.2.rhs ∧
      -- the basic variable has a nonzero coefficient, and the dictionary constant is ≥ 0
      (∃ β, t.2.2.lhs[t.1]? = some β ∧ β ≠ 0 ∧ 0 ≤ t.2.2.rhs / β) ∧
      -- keys
      (∀ w, w ∈ t.2.2.lhs → w ∈ e.2.lhs ∨ t.2.1 = some w) ∧
      -- the artificial variable, if any, is the basic variable and the next id
      (∀ a, t.2.1 = some a → t.1 = a ∧ a = m + 1 ∧ m' = m + 1) ∧
      -- without one, the basic variable is the slack variable
      (t.2.1 = none → e.1 = some t.1) ∧
      -- the row is the equation, where the artificial variable is 0
      (∀ x : Assignment, (∀ a, t.2.1 = some a → x a = 0) →
        (evalLinear t.2.2.lhs x = t.2.2.rhs ↔ evalLinear e.2.lhs x = e.2.rhs)) := by
  obtain ⟨hshape, hrun⟩ := h
  rcases toTableauRow_cases m hshape with ⟨b, κ, hb, hκ, hκ0, hcond, hrow⟩ | hrow
  · rw [hrow] at hrun
    cases hrun
    refine ⟨Nat.le_refl _, rfl, ⟨κ, hκ, hκ0, div_nonneg_of_signum_eq κ _ hcond⟩,
      fun w hw => Or.inl hw, fun a ha => (nomatch ha), fun _ => hb, fun x _ => Iff.rfl⟩
  · rw [hrow] at hrun
    cases hrun
    refine ⟨Nat.le_succ _, rfl, ⟨artCoeff e.2.rhs, TreeMap.getElem?_insert_self, ?_, ?_⟩,
      fun w hw => ?_, fun a ha => ?_, fun h => (nomatch h), fun x hx => ?_⟩
    · unfold artCoeff; split <;> decide
    · unfold artCoeff
      dsimp only
      split
      · rename_i h; rw [Rat.div_def]; grind
      · rename_i h
        have : 0 ≤ -e.2.rhs := by grind
        rw [Rat.div_def, Rat.inv_eq_of_mul_eq_one (by grind : (-1 : SimplexNum) * -1 = 1)]
        grind
    · dsimp only at hw ⊢
      rcases TreeMap.mem_insert.mp hw with h | h
      · exact Or.inr (by rw [compare_eq_iff_eq.mp h])
      · exact Or.inl h
    · cases ha; exact ⟨rfl, rfl, rfl⟩
    · dsimp only
      rw [evalLinear_insert, hx (m + 1) rfl, Rat.mul_zero, Rat.add_zero]

end TableauRow

/-! ## One tableau row to one dictionary row: `tableauInDictionaryForm` -/

section DictionaryRow

/-- The dictionary row of a tableau row with basic variable `b`. -/
abbrev dictRow (b : Var) (row : TableauRow) : DictValue :=
  { varMapSum := (row.lhs.erase b).map (fun _ c => (-c) / ((row.lhs[b]?).getD 1))
    constant := row.rhs / ((row.lhs[b]?).getD 1) }

theorem getElem?_tableauInDictionaryForm (t : Tableau) (b : Var) :
    (tableauInDictionaryForm t)[b]? = t[b]?.map (dictRow b) := by
  rw [tableauInDictionaryForm, TreeMap.getElem?_map]

/-- The dictionary row says what the tableau row says, when the basic coefficient is not 0. -/
theorem value_dictRow_iff {b : Var} {row : TableauRow} {β : SimplexNum}
    (hβ : row.lhs[b]? = some β) (hβ0 : β ≠ 0) (x : Assignment) :
    x b = (dictRow b row).value x ↔ evalLinear row.lhs x = row.rhs := by
  simp [DictValue.value, hβ, coeff_of_getElem?_eq_some hβ]
  constructor
  · intro h
    have := Rat.div_mul_cancel (a := row.rhs) hβ0
    have h2 := Rat.div_mul_cancel (a := -(evalLinear row.lhs x - β * x b)) hβ0
    grind
  · intro h
    rw [h]
    have h2 : (row.rhs - β * x b) = -(β * x b - row.rhs) := by grind
    rw [Rat.div_def, Rat.div_def]
    have := Rat.mul_inv_cancel β hβ0
    grind

/-- The coefficients of a dictionary row: 0 at the basic variable and at every variable that
is not a key of the tableau row. -/
theorem coeff_dictRow_eq_zero {b w : Var} {row : TableauRow} (h : w = b ∨ w ∉ row.lhs) :
    coeff (dictRow b row).varMapSum w = 0 := by
  dsimp only
  rw [coeff_map _ (fun c => (-c) / ((row.lhs[b]?).getD 1)) (by rw [Rat.div_def]; grind),
    coeff_erase]
  rcases h with rfl | h
  · simp [Rat.div_def]
  · split
    · simp [Rat.div_def]
    · rw [coeff_of_not_mem h]; simp [Rat.div_def]

end DictionaryRow

end Linear.Simplex

/-! # Part 4: the first half of `runPhaseOne`, the lists -/

namespace Linear.Simplex

open Std

/-! ## `systemInStandardForm`: the invariant through `mapAccumL` -/

section StandardForm

/-- Neither equation's slack variable is a key of the other equation. -/
def SlackCompat (e e' : Option Var × PolyConstraint) : Prop :=
  (∀ s, e.1 = some s → s ∉ e'.2.lhs) ∧ (∀ s, e'.1 = some s → s ∉ e.2.lhs)

/-- **The run of `toStandardEquation` over a list**, from state `n` above every key: every
equation comes from a constraint and every constraint has its equation; slack ids are above
`n` and at most the final state; no equation mentions another equation's slack variable. -/
theorem stdForm_facts (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) :
    n ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1 ∧
    (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      (∃ c ∈ V, IsStd c e) ∧ ∀ s, e.1 = some s →
        n < s ∧ s ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1) ∧
    (∀ c ∈ V, ∃ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      IsStd c e ∧ ∀ s, e.1 = some s → n < s) ∧
    (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.Pairwise SlackCompat := by
  induction V generalizing n with
  | nil => exact ⟨Nat.le_refl _, fun _ h => (nomatch h), fun _ h => (nomatch h), List.Pairwise.nil⟩
  | cons c V ih =>
    rw [mapAccumL_cons]
    obtain ⟨hle, hslack⟩ := toStandardEquation_state n c
    have hkeys' : ∀ c' ∈ V, ∀ w, w ∈ c'.lhs →
        w ≤ (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 :=
      fun c' hc' w hw => Nat.le_trans (hkeys c' (List.mem_cons_of_mem _ hc') w hw) hle
    obtain ⟨hle', hback, hfwd, hpair⟩ := ih _ hkeys'
    have hstd : IsStd c (runPhaseOne.systemInStandardForm.toStandardEquation n c).2 := ⟨n, rfl⟩
    refine ⟨Nat.le_trans hle hle', fun e he => ?_, fun c' hc' => ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · refine ⟨⟨c, List.mem_cons_self, hstd⟩, fun s hs => ?_⟩
        obtain ⟨rfl, h1⟩ := hslack s hs
        exact ⟨Nat.lt_succ_self n, h1 ▸ hle'⟩
      · obtain ⟨⟨c', hc', hstd'⟩, hb⟩ := hback e he
        exact ⟨⟨c', List.mem_cons_of_mem _ hc', hstd'⟩,
          fun s hs => ⟨Nat.lt_of_le_of_lt hle (hb s hs).1, (hb s hs).2⟩⟩
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨_, List.mem_cons_self, hstd, fun s hs => (hslack s hs).1 ▸ Nat.lt_succ_self n⟩
      · obtain ⟨e, he, hstd', hb⟩ := hfwd c' hc'
        exact ⟨e, List.mem_cons_of_mem _ he, hstd', fun s hs => Nat.lt_of_le_of_lt hle (hb s hs)⟩
    · refine List.pairwise_cons.mpr ⟨fun e' he' => ?_, hpair⟩
      obtain ⟨⟨c', hc', hstd'⟩, hb⟩ := hback e' he'
      refine ⟨fun s hs hmem => ?_, fun s' hs' hmem => ?_⟩
      · -- the head's slack variable is the tail's start state
        obtain ⟨rfl, h1⟩ := hslack s hs
        rcases hstd'.shape.2.1 _ hmem with h | h
        · exact absurd (hkeys c' (List.mem_cons_of_mem _ hc') _ h) (Nat.not_succ_le_self n)
        · exact absurd (hb _ h).1 (by rw [h1]; exact Nat.lt_irrefl _)
      · have hgt := (hb s' hs').1
        rcases hstd.shape.2.1 _ hmem with h | h
        · exact absurd (Nat.le_trans (hkeys c List.mem_cons_self _ h) hle) (Nat.not_le.mpr hgt)
        · obtain ⟨-, h1⟩ := hslack s' h
          rw [h1] at hgt
          exact absurd (hslack s' h).1 (Nat.ne_of_gt hgt)

/-- **From the constraints to the equations**: slack values that make every equation hold. -/
theorem stdForm_extend (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) {y : Assignment} (hy : ∀ c ∈ V, c.Holds y) :
    ∃ x : Assignment,
      (∀ w, (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          e.1 ≠ some w) → x w = y w) ∧
      (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          ∀ s, e.1 = some s → 0 ≤ x s) ∧
      ∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
        e.2.Holds x := by
  induction V generalizing n y with
  | nil => exact ⟨y, fun _ _ => rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons c V ih =>
    rw [mapAccumL_cons]
    obtain ⟨hle, hslack⟩ := toStandardEquation_state n c
    have hfresh : n + 1 ∉ c.lhs := fun h =>
      absurd (hkeys c List.mem_cons_self _ h) (Nat.not_succ_le_self n)
    obtain ⟨t, ht, hhead⟩ := toStandardEquation_holds n c (hy c List.mem_cons_self) hfresh
    -- the assignment with the head's slack value
    have hkeys' : ∀ c' ∈ V, ∀ w, w ∈ c'.lhs →
        w ≤ (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 :=
      fun c' hc' w hw => Nat.le_trans (hkeys c' (List.mem_cons_of_mem _ hc') w hw) hle
    have hy' : ∀ c' ∈ V, c'.Holds
        (fun w => if (runPhaseOne.systemInStandardForm.toStandardEquation n c).2.1 = some w
          then t else y w) := by
      intro c' hc'
      refine (PolyConstraint.holds_congr fun w hw => ?_).mpr (hy c' (List.mem_cons_of_mem _ hc'))
      have hne : (runPhaseOne.systemInStandardForm.toStandardEquation n c).2.1 ≠ some w := by
        intro h
        obtain ⟨rfl, -⟩ := hslack w h
        exact absurd (hkeys c' (List.mem_cons_of_mem _ hc') _ hw) (Nat.not_succ_le_self n)
      simp only [hne, ↓reduceIte]
    obtain ⟨x, hagree, hnn, hholds⟩ := ih _ hkeys' hy'
    obtain ⟨-, hback, -, -⟩ := stdForm_facts _ V hkeys'
    -- a variable at or below the tail's start state is not a slack variable of the tail
    have hnot : ∀ w, w ≤ (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 →
        ∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
          (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 V).2, e.1 ≠ some w :=
      fun w hw e he h => absurd hw (Nat.not_le.mpr ((hback e he).2 w h).1)
    refine ⟨x, fun w hw => ?_, fun e he s hs => ?_, fun e he => ?_⟩
    · rw [hagree w fun e he => hw e (List.mem_cons_of_mem _ he)]
      simp only [hw _ List.mem_cons_self, ↓reduceIte]
    · rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨rfl, h1⟩ := hslack s hs
        rw [hagree _ (hnot _ (by rw [h1]; exact Nat.le_refl _))]
        simp only [hs, ↓reduceIte]
        exact ht
      · exact hnn e he s hs
    · rcases List.mem_cons.mp he with rfl | he
      · refine (PolyConstraint.holds_congr fun w hw => ?_).mpr hhead
        refine hagree w (hnot w ?_)
        have hstd : IsStd c (runPhaseOne.systemInStandardForm.toStandardEquation n c).2 := ⟨n, rfl⟩
        rcases hstd.shape.2.1 w hw with h | h
        · exact Nat.le_trans (hkeys c List.mem_cons_self w h) hle
        · obtain ⟨rfl, h1⟩ := hslack w h
          rw [h1]; exact Nat.le_refl _
      · exact hholds e he

end StandardForm

/-! ## `systemWithArtificialVars`: the invariant through `mapAccumLM` -/

section ArtificialVars

/-- Neither row's basic variable is a key of the other row. -/
def RowCompat (t t' : Var × Option Var × TableauRow) : Prop :=
  t.1 ∉ t'.2.2.lhs ∧ t'.1 ∉ t.2.2.lhs

/-- **The run of `toTableauRow` over a list of well-shaped equations** answers. -/
theorem tableauRows_ok (m : Var) (eqs : List (Option Var × PolyConstraint))
    (hshape : ∀ e ∈ eqs, WellShaped e) :
    ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
      = .ok (m', built) := by
  obtain ⟨m', built, h, -⟩ := mapAccumLM_eq_ok_of_forall (fun _ => True) (s := m) trivial
    (fun s e he _ => by
      rcases toTableauRow_cases s (hshape e he) with ⟨b, κ, -, -, -, -, h⟩ | h
      · exact ⟨_, _, h, trivial⟩
      · exact ⟨_, _, h, trivial⟩)
  exact ⟨m', built, h⟩

/-- **The rows it builds**: every row comes from an equation and every equation has its row;
artificial ids are above the start state and at most the final state. -/
theorem tableauRows_facts {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    m ≤ m' ∧
    (∀ t ∈ built, (∃ e ∈ eqs, ∃ k k', IsRow k k' e t) ∧
      ∀ a, t.2.1 = some a → m < a ∧ a ≤ m') ∧
    (∀ e ∈ eqs, ∃ t ∈ built, ∃ k k', IsRow k k' e t) := by
  induction eqs generalizing m built with
  | nil =>
    obtain ⟨rfl, rfl⟩ := (mapAccumLM_nil_eq_ok _ _ _ _).mp h
    exact ⟨Nat.le_refl _, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons e eqs ih =>
    obtain ⟨m₁, t, built', ht, hrest, rfl⟩ := (mapAccumLM_cons_eq_ok _ _ _ _ _ _).mp h
    have hrow : IsRow m m₁ e t := ⟨hshape e List.mem_cons_self, ht⟩
    obtain ⟨hle, -, -, -, hart, -, -⟩ := hrow.facts
    obtain ⟨hle', hback, hfwd⟩ := ih (fun e' he' => hshape e' (List.mem_cons_of_mem _ he')) hrest
    refine ⟨Nat.le_trans hle hle', fun t' ht' => ?_, fun e' he' => ?_⟩
    · rcases List.mem_cons.mp ht' with rfl | ht'
      · refine ⟨⟨e, List.mem_cons_self, m, m₁, hrow⟩, fun a ha => ?_⟩
        obtain ⟨-, rfl, h1⟩ := hart a ha
        exact ⟨Nat.lt_succ_self m, h1 ▸ hle'⟩
      · obtain ⟨⟨e', he', hr⟩, hb⟩ := hback t' ht'
        exact ⟨⟨e', List.mem_cons_of_mem _ he', hr⟩,
          fun a ha => ⟨Nat.lt_of_le_of_lt hle (hb a ha).1, (hb a ha).2⟩⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨t, List.mem_cons_self, m, m₁, hrow⟩
      · obtain ⟨t', ht', hr⟩ := hfwd e' he'
        exact ⟨t', List.mem_cons_of_mem _ ht', hr⟩

/-- **No row mentions another row's basic variable.** -/
theorem tableauRows_pairwise {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (hkeys : ∀ e ∈ eqs, ∀ w, w ∈ e.2.lhs → w ≤ m) (hcompat : eqs.Pairwise SlackCompat)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    built.Pairwise RowCompat := by
  induction eqs generalizing m built with
  | nil =>
    obtain ⟨-, rfl⟩ := (mapAccumLM_nil_eq_ok _ _ _ _).mp h
    exact List.Pairwise.nil
  | cons e eqs ih =>
    obtain ⟨m₁, t, built', ht, hrest, rfl⟩ := (mapAccumLM_cons_eq_ok _ _ _ _ _ _).mp h
    have hrow : IsRow m m₁ e t := ⟨hshape e List.mem_cons_self, ht⟩
    obtain ⟨hle, -, -, hkeyt, hart, hnone, -⟩ := hrow.facts
    have hshape' := fun e' he' => hshape e' (List.mem_cons_of_mem _ he')
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hcompat
    obtain ⟨-, hback, -⟩ := tableauRows_facts hshape' hrest
    refine List.pairwise_cons.mpr ⟨fun t' ht' => ?_,
      ih hshape' (fun e' he' w hw => Nat.le_trans (hkeys e' (List.mem_cons_of_mem _ he') w hw) hle)
        htail hrest⟩
    obtain ⟨⟨e', he', k, k', hrow'⟩, hb'⟩ := hback t' ht'
    obtain ⟨-, -, -, hkeyt', hart', hnone', -⟩ := hrow'.facts
    obtain ⟨hc1, hc2⟩ := hhead e' he'
    -- the slack variable of an equation is one of its keys, so it is at most `m`
    have hslack_le : ∀ (e₀ : Option Var × PolyConstraint), e₀ ∈ e :: eqs → ∀ s, e₀.1 = some s →
        s ≤ m := fun e₀ he₀ s hs => by
      obtain ⟨κ, hκ, -⟩ := (hshape e₀ he₀).2 s hs
      exact hkeys e₀ he₀ s (mem_of_getElem?_eq_some hκ)
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · -- the head's basic variable in a tail row
      cases hma : t.2.1 with
      | some a =>
        obtain ⟨hta, rfl, h1⟩ := hart a hma
        rw [hta] at hmem
        rcases hkeyt' _ hmem with hk | hk
        · exact absurd (hkeys e' (List.mem_cons_of_mem _ he') _ hk) (Nat.not_succ_le_self m)
        · exact absurd (hb' _ hk).1 (by rw [h1]; exact Nat.lt_irrefl _)
      | none =>
        have hs := hnone hma
        rcases hkeyt' _ hmem with hk | hk
        · exact hc1 _ hs hk
        · exact absurd (Nat.lt_of_le_of_lt hle (hb' _ hk).1)
            (Nat.not_lt.mpr (hslack_le e List.mem_cons_self _ hs))
    · -- a tail row's basic variable in the head row
      cases hma' : t'.2.1 with
      | some a' =>
        obtain ⟨hta', -, -⟩ := hart' a' hma'
        have hgt := (hb' a' hma').1
        rw [hta'] at hmem
        rcases hkeyt _ hmem with hk | hk
        · exact absurd (Nat.le_trans (hkeys e List.mem_cons_self _ hk) hle) (Nat.not_le.mpr hgt)
        · obtain ⟨-, rfl, h1⟩ := hart a' hk
          rw [h1] at hgt
          exact Nat.lt_irrefl _ hgt
      | none =>
        have hs' := hnone' hma'
        rcases hkeyt _ hmem with hk | hk
        · exact hc2 _ hs' hk
        · obtain ⟨-, h2, -⟩ := hart _ hk
          exact absurd (hslack_le e' (List.mem_cons_of_mem _ he') _ hs')
            (by rw [h2]; exact Nat.not_succ_le_self m)

end ArtificialVars

/-! ## Lookups in the tableau built from the rows -/

section Lookup

/-- A symmetric relation that holds pairwise holds between any two different elements. -/
theorem pairwise_forall_mem {α : Type} {R : α → α → Prop} (hsymm : ∀ a b, R a b → R b a)
    {l : List α} (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hax | ha'
    · rcases List.mem_cons.mp hb with hbx | hb'
      · exact Or.inl (hax.trans hbx.symm)
      · exact Or.inr (hax ▸ hx b hb')
    · rcases List.mem_cons.mp hb with hbx | hb'
      · exact Or.inr (hsymm _ _ (hbx ▸ hx a ha'))
      · exact ih hxs ha' hb'

theorem RowCompat.symm {t t' : Var × Option Var × TableauRow} (h : RowCompat t t') :
    RowCompat t' t := ⟨h.2, h.1⟩

/-- The tableau `systemWithArtificialVars` returns, as a function of the built rows. -/
abbrev tableauOf (built : List (Var × Option Var × TableauRow)) : Tableau :=
  TreeMap.ofList (built.map (fun t => (t.1, t.2.2)))

/-- **The rows of the tableau are the built rows**, when every row has its basic variable as a
key and no row mentions another row's basic variable. -/
theorem getElem?_tableauOf {built : List (Var × Option Var × TableauRow)}
    (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs) (hpair : built.Pairwise RowCompat) (b : Var)
    (row : TableauRow) :
    (tableauOf built)[b]? = some row ↔ ∃ t ∈ built, t.1 = b ∧ t.2.2 = row := by
  have hdistinct : (built.map (fun t => (t.1, t.2.2))).Pairwise
      (fun p q => ¬ compare p.1 q.1 = .eq) := by
    rw [List.pairwise_map]
    refine hpair.imp_of_mem ?_
    intro t t' ht ht' hc heq
    exact hc.1 ((compare_eq_iff_eq.mp heq) ▸ hself t' ht')
  constructor
  · intro h
    have hmem : b ∈ tableauOf built := mem_of_getElem?_eq_some h
    rw [TreeMap.mem_ofList, List.contains_iff_mem, List.map_map] at hmem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    refine ⟨t, ht, rfl, ?_⟩
    have := TreeMap.getElem?_ofList_of_mem (k := t.1) (k' := t.1) (v := t.2.2)
      (compare_eq_iff_eq.mpr rfl) hdistinct (List.mem_map.mpr ⟨t, ht, rfl⟩)
    dsimp only [Function.comp_apply] at h
    rw [this] at h
    exact Option.some.inj h
  · rintro ⟨t, ht, rfl, rfl⟩
    exact TreeMap.getElem?_ofList_of_mem (compare_eq_iff_eq.mpr rfl) hdistinct
      (List.mem_map.mpr ⟨t, ht, rfl⟩)

end Lookup

end Linear.Simplex

/-! # Part 5: the first half of `runPhaseOne` establishes the interface -/

namespace Linear.Simplex

open Std

section Bounds

/-- Every reserved id and every key of a constraint is at most the starting id. -/
theorem le_maxVar {reserved : TreeSet Var} {cs : List PolyConstraint} {v : Var}
    (h : v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    v ≤ (reserved ∪ collectAllVars [] cs).max?.getD 0 := by
  have hmem : v ∈ reserved ∪ collectAllVars [] cs := by
    rw [TreeSet.mem_union_iff]
    rcases h with h | ⟨c, hc, hv⟩
    · exact Or.inl h
    · right
      simp only [collectAllVars, List.map_nil, List.nil_append, mem_unions_map, mem_keysSet]
      exact ⟨c, hc, hv⟩
  cases hmax : (reserved ∪ collectAllVars [] cs).max? with
  | none =>
    rw [TreeSet.max?_eq_none_iff] at hmax
    exact absurd hmem (TreeSet.isEmpty_iff_forall_not_mem.mp hmax v)
  | some km =>
    have := (TreeSet.max?_eq_some_iff_mem_and_forall.mp hmax).2 v hmem
    simpa [Nat.isLE_compare] using this

/-- The id after a list of fresh ids: at least the start, and at least every id of the list. -/
theorem max?_getD_bounds {l : List Var} {k : Var} (h : ∀ a ∈ l, k < a) :
    k ≤ l.max?.getD k ∧ ∀ a ∈ l, a ≤ l.max?.getD k := by
  refine ⟨?_, fun a ha => List.le_max?_getD_of_mem ha⟩
  cases l with
  | nil => exact Nat.le_refl _
  | cons a l =>
    exact Nat.le_trans (Nat.le_of_lt (h a List.mem_cons_self))
      (List.le_max?_getD_of_mem List.mem_cons_self)

end Bounds

section Inversion

theorem WellShaped.holds_iff {e : Option Var × PolyConstraint} (h : WellShaped e)
    (x : Assignment) : e.2.Holds x ↔ evalLinear e.2.lhs x = e.2.rhs := by
  obtain ⟨ms, q⟩ := e
  cases q with
  | leq l r => cases h.1
  | geq l r => cases h.1
  | eq l r => exact Iff.rfl

/-- `systemInStandardForm`, as the run of `toStandardEquation`. -/
theorem systemInStandardForm_eq (V : List PolyConstraint) (n : Var) :
    runPhaseOne.systemInStandardForm V n
      = ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
         ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.filterMap
            (fun e => e.1)).reverse) := rfl

/-- A successful `systemWithArtificialVars`, as the run of `toTableauRow`. -/
theorem systemWithArtificialVars_eq_ok {eqs : List (Option Var × PolyConstraint)} {m : Var}
    {r : Tableau × List Var} :
    runPhaseOne.systemWithArtificialVars eqs m = .ok r ↔
      ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
          = .ok (m', built) ∧
        r = (tableauOf built, built.filterMap (fun t => t.2.1)) := by
  unfold runPhaseOne.systemWithArtificialVars
  constructor
  · intro h
    obtain ⟨⟨m', built⟩, hb, hr⟩ := bind_eq_ok.mp h
    exact ⟨m', built, hb, (pure_eq_ok.mp hr).symm⟩
  · rintro ⟨m', built, hb, rfl⟩
    rw [hb]
    rfl

/-- **`phaseOneStart`, taken apart.** -/
theorem phaseOneStart_eq_ok {reserved : TreeSet Var} {cs : List PolyConstraint}
    {start : FeasibleSystem} :
    phaseOneStart reserved cs = .ok start ↔
      ∃ m' built,
        mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow
            (((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                  (fun e => e.1)).reverse.max?.getD ((reserved ∪ collectAllVars [] cs).max?.getD 0))
            (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
              ((reserved ∪ collectAllVars [] cs).max?.getD 0)
              ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2
          = .ok (m', built) ∧
        start =
          { dict := tableauInDictionaryForm (tableauOf built)
            slackVars :=
              ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                  (fun e => e.1)).reverse
            artificialVars := built.filterMap (fun t => t.2.1)
            objectiveVar :=
              (built.filterMap (fun t => t.2.1)).max?.getD
                (((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                  ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                  ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                    (fun e => e.1)).reverse.max?.getD
                  ((reserved ∪ collectAllVars [] cs).max?.getD 0)) + 1 } := by
  unfold phaseOneStart
  simp only [systemInStandardForm_eq]
  constructor
  · intro h
    obtain ⟨⟨tab, arts⟩, hsys, hr⟩ := bind_eq_ok.mp h
    obtain ⟨m', built, hb, hta⟩ := systemWithArtificialVars_eq_ok.mp hsys
    cases hta
    exact ⟨m', built, hb, (pure_eq_ok.mp hr).symm⟩
  · rintro ⟨m', built, hb, rfl⟩
    rw [systemWithArtificialVars_eq_ok.mpr ⟨m', built, hb, rfl⟩]
    rfl

end Inversion

/-! ## The interface holds -/

section Spec

variable {reserved : TreeSet Var} {cs : List PolyConstraint}

/-- **The first half of `runPhaseOne` answers.** -/
theorem phaseOneStart_ok (S : SimplifyFacts) (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start := by
  have hkeysV : ∀ c ∈ (simplifySystem cs).filter (fun c => !isConstantConstraint c),
      ∀ w, w ∈ c.lhs → w ≤ (reserved ∪ collectAllVars [] cs).max?.getD 0 :=
    fun c hc w hw => le_maxVar (Or.inr (S.mem_lhs_of_mem_variableConstraints hc hw))
  obtain ⟨-, hback, -, -⟩ := stdForm_facts _ _ hkeysV
  obtain ⟨m', built, hb⟩ := tableauRows_ok _ _ fun e he => by
    obtain ⟨⟨c, -, hstd⟩, -⟩ := hback e he
    exact hstd.wellShaped
  exact ⟨_, phaseOneStart_eq_ok.mpr ⟨m', built, hb, rfl⟩⟩

/-- **The first half of `runPhaseOne` establishes the interface.** -/
theorem phaseOneStart_spec (S : SimplifyFacts) {start : FeasibleSystem}
    (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start := by
  obtain ⟨m', built, hbuilt, rfl⟩ := phaseOneStart_eq_ok.mp h
  -- names for the pieces
  generalize hn₀ : (reserved ∪ collectAllVars [] cs).max?.getD 0 = n₀ at hbuilt ⊢
  generalize hV : (simplifySystem cs).filter (fun c => !isConstantConstraint c) = V at hbuilt ⊢
  have hkeysV : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n₀ := fun c hc w hw => by
    rw [← hn₀]
    exact le_maxVar (Or.inr (S.mem_lhs_of_mem_variableConstraints (hV ▸ hc) hw))
  obtain ⟨-, hback, hfwd, hpairE⟩ := stdForm_facts n₀ V hkeysV
  have hextend := @stdForm_extend n₀ V hkeysV
  generalize heqs : (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n₀ V).2 = eqs
    at hbuilt hback hfwd hpairE hextend ⊢
  have hshape : ∀ e ∈ eqs, WellShaped e := fun e he => by
    obtain ⟨⟨c, -, hstd⟩, -⟩ := hback e he
    exact hstd.wellShaped
  have hslack_mem : ∀ s, s ∈ (eqs.filterMap (fun e => e.1)).reverse ↔ ∃ e ∈ eqs, e.1 = some s :=
    fun s => by rw [List.mem_reverse, List.mem_filterMap]
  have hslack_gt : ∀ s ∈ (eqs.filterMap (fun e => e.1)).reverse, n₀ < s := fun s hs => by
    obtain ⟨e, he, hes⟩ := (hslack_mem s).mp hs
    exact ((hback e he).2 s hes).1
  obtain ⟨hn₀₁, hslack_le⟩ := max?_getD_bounds hslack_gt
  generalize hn₁ : (eqs.filterMap (fun e => e.1)).reverse.max?.getD n₀ = n₁
    at hbuilt hn₀₁ hslack_le ⊢
  have hkeysE : ∀ e ∈ eqs, ∀ w, w ∈ e.2.lhs → w ≤ n₁ := fun e he w hw => by
    obtain ⟨⟨c, hc, hstd⟩, -⟩ := hback e he
    rcases hstd.shape.2.1 w hw with h | h
    · exact Nat.le_trans (hkeysV c hc w h) hn₀₁
    · exact hslack_le w ((hslack_mem w).mpr ⟨e, he, h⟩)
  obtain ⟨-, hbackB, hfwdB⟩ := tableauRows_facts hshape hbuilt
  have hpairB := tableauRows_pairwise hshape hkeysE hpairE hbuilt
  have hart_mem : ∀ a, a ∈ built.filterMap (fun t => t.2.1) ↔ ∃ t ∈ built, t.2.1 = some a :=
    fun a => List.mem_filterMap
  have hart_gt : ∀ a ∈ built.filterMap (fun t => t.2.1), n₁ < a := fun a ha => by
    obtain ⟨t, ht, hta⟩ := (hart_mem a).mp ha
    exact ((hbackB t ht).2 a hta).1
  obtain ⟨hn₁z, hart_le⟩ := max?_getD_bounds hart_gt
  generalize hzp : (built.filterMap (fun t => t.2.1)).max?.getD n₁ = zp at hn₁z hart_le ⊢
  -- every built row: its own facts
  have hrowfacts : ∀ t ∈ built, ∃ e ∈ eqs, ∃ k k', IsRow k k' e t := fun t ht => (hbackB t ht).1
  have hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs := fun t ht => by
    obtain ⟨e, -, k, k', hrow⟩ := hrowfacts t ht
    obtain ⟨-, -, ⟨β, hβ, -, -⟩, -⟩ := hrow.facts
    exact mem_of_getElem?_eq_some hβ
  have hkeysT : ∀ t ∈ built, ∀ w, w ∈ t.2.2.lhs → w ≤ zp := fun t ht w hw => by
    obtain ⟨e, he, k, k', hrow⟩ := hrowfacts t ht
    obtain ⟨-, -, -, hkey, -, -, -⟩ := hrow.facts
    rcases hkey w hw with h | h
    · exact Nat.le_trans (hkeysE e he w h) hn₁z
    · exact hart_le w ((hart_mem w).mpr ⟨t, ht, h⟩)
  -- the rows of the dictionary
  have hlook : ∀ (b : Var) (dr : DictValue),
      (tableauInDictionaryForm (tableauOf built))[b]? = some dr ↔
        ∃ t ∈ built, t.1 = b ∧ dr = dictRow b t.2.2 := fun b dr => by
    rw [getElem?_tableauInDictionaryForm, Option.map_eq_some_iff]
    constructor
    · rintro ⟨row, hrow, rfl⟩
      obtain ⟨t, ht, hb, rfl⟩ := (getElem?_tableauOf hself hpairB b row).mp hrow
      exact ⟨t, ht, hb, rfl⟩
    · rintro ⟨t, ht, hb, rfl⟩
      exact ⟨t.2.2, (getElem?_tableauOf hself hpairB b t.2.2).mpr ⟨t, ht, hb, rfl⟩, rfl⟩
  have hmemD : ∀ b, b ∈ tableauInDictionaryForm (tableauOf built) → ∃ t ∈ built, t.1 = b :=
    fun b hb => by
      rw [TreeMap.mem_iff_isSome_getElem?] at hb
      obtain ⟨dr, hdr⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨t, ht, htb, -⟩ := (hlook b dr).mp hdr
      exact ⟨t, ht, htb⟩
  -- a row holds exactly when its equation does, at an assignment that is 0 on the artificials
  have hrow_iff : ∀ t ∈ built, ∀ e ∈ eqs, ∀ k k', IsRow k k' e t → ∀ x : Assignment,
      (∀ a ∈ built.filterMap (fun t => t.2.1), x a = 0) →
      (x t.1 = (dictRow t.1 t.2.2).value x ↔ e.2.Holds x) := fun t ht e he k k' hrow x hx => by
    obtain ⟨-, -, ⟨β, hβ, hβ0, -⟩, -, -, -, hsem⟩ := hrow.facts
    rw [value_dictRow_iff hβ hβ0 x, (hshape e he).holds_iff x]
    rw [hsem x fun a ha => hx a ((hart_mem a).mpr ⟨t, ht, ha⟩)]
  refine
    { feasible := ⟨fun w dr hw b hb => ?_, fun w dr hw _ => ?_⟩
      objective_not_mem := fun hm => ?_
      objective_not_key := fun w dr hw => ?_
      artificial_mem := fun a ha => ?_
      objective_not_artificial := fun ha => ?_
      fresh := fun v hv => ?_
      extend := fun y hy => ?_
      restrict := fun x hs hn hart c hc => ?_ }
  · -- well formed
    obtain ⟨t, ht, rfl, rfl⟩ := (hlook w dr).mp hw
    obtain ⟨t', ht', rfl⟩ := hmemD b hb
    rcases pairwise_forall_mem (fun _ _ => RowCompat.symm) hpairB ht' ht with rfl | hc
    · exact coeff_dictRow_eq_zero (Or.inl rfl)
    · exact coeff_dictRow_eq_zero (Or.inr hc.1)
  · -- constants
    obtain ⟨t, ht, rfl, rfl⟩ := (hlook w dr).mp hw
    obtain ⟨e, -, k, k', hrow⟩ := hrowfacts t ht
    obtain ⟨-, -, ⟨β, hβ, -, hnn⟩, -⟩ := hrow.facts
    dsimp only
    rw [hβ]
    exact hnn
  · dsimp only at hm
    obtain ⟨t, ht, htz⟩ := hmemD _ hm
    have hle := hkeysT t ht t.1 (hself t ht)
    rw [htz] at hle
    exact absurd hle (Nat.not_succ_le_self zp)
  · obtain ⟨t, ht, rfl, rfl⟩ := (hlook w dr).mp hw
    exact coeff_dictRow_eq_zero (Or.inr fun hm =>
      absurd (hkeysT t ht _ hm) (Nat.not_succ_le_self zp))
  · dsimp only at ha ⊢
    obtain ⟨t, ht, hta⟩ := (hart_mem a).mp ha
    obtain ⟨e, -, k, k', hrow⟩ := hrowfacts t ht
    obtain ⟨-, -, -, -, hart, -, -⟩ := hrow.facts
    exact mem_of_getElem?_eq_some ((hlook a _).mpr ⟨t, ht, (hart a hta).1, rfl⟩)
  · exact absurd (hart_le _ ha) (Nat.not_succ_le_self zp)
  · have hv₀ : v ≤ n₀ := hn₀ ▸ le_maxVar hv
    dsimp only
    refine ⟨fun hs => ?_, fun ha => ?_, fun hz => ?_⟩
    · exact absurd hv₀ (Nat.not_le.mpr (hslack_gt v hs))
    · exact absurd (Nat.le_trans hv₀ hn₀₁) (Nat.not_le.mpr (hart_gt v ha))
    · have hle := Nat.le_trans (Nat.le_trans hv₀ hn₀₁) hn₁z
      rw [hz] at hle
      exact absurd hle (Nat.not_succ_le_self zp)
  · -- extend
    have hyV : ∀ c ∈ V, c.Holds y := by
      rw [← hV]
      exact (S.variableConstraints_holds_iff hcs y).mpr hy.2
    obtain ⟨xA, hagree, hnn, hholds⟩ := hextend hyV
    let x : Assignment := fun v => if v ∈ built.filterMap (fun t => t.2.1) then 0 else xA v
    have hx0 : ∀ a ∈ built.filterMap (fun t => t.2.1), x a = 0 := fun a ha => by
      simp only [x, ha, ↓reduceIte]
    have hxA : ∀ v, v ∉ built.filterMap (fun t => t.2.1) → x v = xA v := fun v hv => by
      simp only [x, hv, ↓reduceIte]
    refine ⟨x, fun w dr hw => ?_, fun v _ => ?_, hx0, fun v hvs hva _ => ?_⟩
    · obtain ⟨t, ht, rfl, rfl⟩ := (hlook w dr).mp hw
      obtain ⟨e, he, k, k', hrow⟩ := hrowfacts t ht
      refine (hrow_iff t ht e he k k' hrow x hx0).mpr ?_
      refine (PolyConstraint.holds_congr fun w hw => ?_).mpr (hholds e he)
      exact hxA w fun hm => absurd (hkeysE e he w hw) (Nat.not_le.mpr (hart_gt w hm))
    · by_cases hva : v ∈ built.filterMap (fun t => t.2.1)
      · rw [hx0 v hva]; exact Rat.le_refl
      · rw [hxA v hva]
        by_cases hsl : ∃ e ∈ eqs, e.1 = some v
        · obtain ⟨e, he, hes⟩ := hsl
          exact hnn e he v hes
        · rw [hagree v fun e he hes => hsl ⟨e, he, hes⟩]
          exact hy.1 v
    · dsimp only at hvs hva
      rw [hxA v hva]
      exact hagree v fun e he hes => hvs ((hslack_mem v).mpr ⟨e, he, hes⟩)
  · -- restrict
    dsimp only at hs hn hart
    refine (S.variableConstraints_holds_iff hcs x).mp (fun c hc => ?_) c hc
    rw [hV] at hc
    obtain ⟨e, he, hstd, hgt⟩ := hfwd c hc
    obtain ⟨t, ht, k, k', hrow⟩ := hfwdB e he
    have hrowD := (hlook t.1 _).mpr ⟨t, ht, rfl, rfl⟩
    have heq := (hrow_iff t ht e he k k' hrow x hart).mp (hs t.1 _ hrowD)
    refine hstd.holds_of_holds heq fun s hes => ⟨fun hm => ?_, hn s fun hz => ?_⟩
    · exact absurd (hkeysV c hc s hm) (Nat.not_le.mpr (hgt s hes))
    · have hle := Nat.le_trans (hslack_le s ((hslack_mem s).mpr ⟨e, he, hes⟩)) hn₁z
      rw [hz] at hle
      exact absurd hle (Nat.not_succ_le_self zp)

/-- Part A, proved: `StartFacts` follows from the simplify-system facts. -/
theorem startFacts (S : SimplifyFacts) : StartFacts :=
  ⟨phaseOneStart_ok S, fun hcs h => phaseOneStart_spec S hcs h⟩

end Spec

/-! ## The three main theorems, from the simplify-system facts alone -/

section Main

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}

theorem main_none (S : SimplifyFacts)
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y :=
  findFeasibleSolutionReserving_none S (startFacts S) h y

theorem main_some (S : SimplifyFacts) {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs :=
  findFeasibleSolutionReserving_some (startFacts S) h

theorem main_error (S : SimplifyFacts) {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel :=
  findFeasibleSolutionReserving_error (startFacts S) h

end Main

end Linear.Simplex

open Linear.Simplex in
#print axioms main_none
open Linear.Simplex in
#print axioms main_some
open Linear.Simplex in
#print axioms main_error
open Linear.Simplex in
#print axioms FeasibleSystem.Represents.exists_nonnegSolution
open Linear.Simplex in
#print axioms runPhaseOne_eq

/-! # Part 6: consumer check (not a deliverable): is `Represents` enough for phase two?

Phase two starts `simplexPivot` on `fs.dict.insert z row₂`, where `row₂` is its objective row.
What phase two will prove about `row₂` is taken as hypotheses here; everything else comes from
`fs.Represents reserved cs`. -/

namespace Linear.Simplex

open Std

section PhaseTwo

variable {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
  {obj : VarLitMapSum} {row₂ : DictValue} {fuel : Nat}

/-- The phase-two start dictionary is feasible. -/
theorem consumer_feasible (h : fs.Represents reserved cs)
    (hbasic : ∀ b, b ∈ fs.dict → coeff row₂.varMapSum b = 0)
    (hself : coeff row₂.varMapSum fs.objectiveVar = 0) :
    Dict.Feasible fs.objectiveVar (fs.dict.insert fs.objectiveVar row₂) :=
  h.feasible.insert_objective hbasic hself h.objective_not_key

/-- A feasible point of the phase-two start dictionary satisfies the constraints, and its
objective variable has the objective's value. -/
theorem consumer_of_feasiblePoint (h : fs.Represents reserved cs)
    (hvalue : ∀ x, Dict.Sat (fs.dict.erase fs.objectiveVar) x → row₂.value x = evalLinear obj x)
    {x : Assignment}
    (hx : Dict.FeasiblePoint fs.objectiveVar (fs.dict.insert fs.objectiveVar row₂) x) :
    (∀ c ∈ cs, c.Holds x) ∧ x fs.objectiveVar = evalLinear obj x := by
  obtain ⟨hz, hs⟩ := (Dict.sat_insert_iff _ _ _ _).mp hx.sat
  exact ⟨h.restrict x ⟨hs, fun v hv => hx.nonneg hv⟩, hz.trans (hvalue x hs)⟩

/-- A non-negative solution of the constraints is a feasible point of the phase-two start
dictionary, with the objective's value at the objective variable. -/
theorem consumer_of_nonnegSolution (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs)
    (hself : coeff row₂.varMapSum fs.objectiveVar = 0)
    (hvalue : ∀ x, Dict.Sat (fs.dict.erase fs.objectiveVar) x → row₂.value x = evalLinear obj x)
    {y : Assignment} (hy : NonnegSolution cs y) :
    ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.insert fs.objectiveVar row₂) x ∧
      x fs.objectiveVar = evalLinear obj y := by
  obtain ⟨x₀, hx₀, hagree⟩ := h.extend y hy
  have hobj : evalLinear obj x₀ = evalLinear obj y :=
    evalLinear_congr_of_mem obj x₀ y fun v hv => by
      obtain ⟨h1, h2, h3⟩ := h.fresh v (hkeys v hv)
      exact hagree v h1 h2 h3
  refine ⟨fun v => if v = fs.objectiveVar then row₂.value x₀ else x₀ v, ⟨?_, fun v hv => ?_⟩, ?_⟩
  · rw [Dict.sat_insert_iff]
    refine ⟨?_, (Dict.sat_erase_iff _ _ _).mpr fun w r hw hwz => ?_⟩
    · rw [DictValue.value_update_of_coeff_eq_zero row₂ x₀ _ _ hself]
      simp only [↓reduceIte]
    · rw [DictValue.value_update_of_coeff_eq_zero r x₀ _ _ (h.objective_not_key w r hw)]
      simp only [hwz, ↓reduceIte]
      exact (Dict.sat_erase_iff _ _ _).mp hx₀.sat w r hw hwz
  · simp only [hv, ↓reduceIte]
    exact hx₀.nonneg hv
  · simp only [↓reduceIte]
    rw [hvalue x₀ hx₀.sat, hobj]

/-- **"Optimal" transports.** -/
theorem consumer_optimal (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs)
    (hbasic : ∀ b, b ∈ fs.dict → coeff row₂.varMapSum b = 0)
    (hself : coeff row₂.varMapSum fs.objectiveVar = 0)
    (hvalue : ∀ x, Dict.Sat (fs.dict.erase fs.objectiveVar) x → row₂.value x = evalLinear obj x)
    {d' : Dict}
    (hrun : simplexPivot fuel fs.objectiveVar (fs.dict.insert fs.objectiveVar row₂)
      = .ok (some d')) :
    (∀ c ∈ cs, c.Holds (d'.extend (fun _ => 0))) ∧
      (∀ v, v ≠ fs.objectiveVar → 0 ≤ d'.extend (fun _ => 0) v) ∧
      ∀ y, NonnegSolution cs y → evalLinear obj y ≤ evalLinear obj (d'.extend (fun _ => 0)) := by
  obtain ⟨rowz', -, -, -, hpoint, hval, hbound⟩ :=
    simplexPivot_optimal (consumer_feasible h hbasic hself) hrun
  obtain ⟨hcs, hz⟩ := consumer_of_feasiblePoint h hvalue hpoint
  refine ⟨hcs, fun v hv => hpoint.nonneg hv, fun y hy => ?_⟩
  obtain ⟨x, hx, hxz⟩ := consumer_of_nonnegSolution h hkeys hself hvalue hy
  rw [← hxz, ← hz, hval]
  exact hbound x hx

/-- **"Unbounded" transports.** -/
theorem consumer_unbounded (h : fs.Represents reserved cs)
    (hbasic : ∀ b, b ∈ fs.dict → coeff row₂.varMapSum b = 0)
    (hself : coeff row₂.varMapSum fs.objectiveVar = 0)
    (hvalue : ∀ x, Dict.Sat (fs.dict.erase fs.objectiveVar) x → row₂.value x = evalLinear obj x)
    (hrun : simplexPivot fuel fs.objectiveVar (fs.dict.insert fs.objectiveVar row₂) = .ok none)
    (bound : SimplexNum) :
    ∃ y, (∀ c ∈ cs, c.Holds y) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ y v) ∧
      bound < evalLinear obj y := by
  obtain ⟨y, hy, hlt⟩ :=
    simplexPivot_unbounded (consumer_feasible h hbasic hself) hrun bound
  obtain ⟨hcs, hz⟩ := consumer_of_feasiblePoint h hvalue hy
  exact ⟨y, hcs, fun v hv => hy.nonneg hv, hz ▸ hlt⟩

end PhaseTwo

end Linear.Simplex


/-! # Plan review, round 1 (`proof/phase-one`): the reviewer's checks

Everything above this line is the planner's `scratch/All.lean`, unchanged. Scratch style.

* R1: the three assumed statements are the library's, exactly; the three main theorems with no
  hypothesis.
* R2: the three facts about the phase-two objective row that Part 6 assumed, proved of the real
  `phase2ObjectiveRow`.
* R3: phase two's "optimal" and "unbounded" on the real `optimizeFeasibleSystem` and
  `displayResults`, from `Represents`.
* R4: the assembly's `PhaseShape` (transforms plan review, point 2), all six fields.
* R5: the error theorem in the form termination needs.
-/

namespace Linear.Simplex

open Std

/-! ## R1. The assumptions are now real -/

section R1

-- Each assumed statement, as the plan's "What is assumed" prints it, closed by the library
-- theorem with `@` and nothing else: the forms match exactly.
example : ∀ {constraints : List PolyConstraint},
    contradictingConstantConstraints constraints ≠ [] →
      ∀ x : Assignment, ¬ ∀ c ∈ constraints, c.Holds x :=
  @not_holds_of_contradictingConstantConstraints_ne_nil

example : ∀ {constraints : List PolyConstraint},
    contradictingConstantConstraints constraints = [] →
      ∀ x : Assignment,
        (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
          ↔ (∀ c ∈ constraints, c.Holds x) :=
  @variableConstraints_holds_iff

example : ∀ {constraints : List PolyConstraint} {c : PolyConstraint} {v : Var},
    c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c) → v ∈ c.lhs →
      ∃ c' ∈ constraints, v ∈ c'.lhs :=
  @mem_lhs_of_mem_variableConstraints

/-- The planner's hypothesis, discharged. -/
theorem simplifyFacts : SimplifyFacts :=
  ⟨@not_holds_of_contradictingConstantConstraints_ne_nil, @variableConstraints_holds_iff,
    @mem_lhs_of_mem_variableConstraints⟩

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}

theorem real_none (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y := main_none simplifyFacts h y

theorem real_some {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs := main_some simplifyFacts h

theorem real_error {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel :=
  main_error simplifyFacts h

end R1

/-! ## R2. The phase-two objective row

`phase2ObjectiveRow obj d` is a `foldr` of `substitute d` over the sign-normalised objective.
One step adds `c * (the value of v read through d)` to the value of the row, and
`c * (the coefficient of b in what v contributes)` to its coefficient at `b`. -/

section R2

variable {d : Dict} {z : Var} {obj : ObjectiveFunction}

theorem value_phase2_substitute (d : Dict) (x : Assignment) (v : Var) (c : SimplexNum)
    (acc : DictValue) :
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d v c acc).value x
      = acc.value x + c * d.extend x v := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.substitute
  cases h : d[v]? with
  | none =>
    simp only [DictValue.value, d.extend_of_getElem?_eq_none x h]
    rw [show (fun new old : SimplexNum => new + old) = (· + ·) from rfl, evalLinear_insertWith_add]
    grind
  | some row =>
    simp only [DictValue.value, d.extend_of_getElem?_eq_some x h, evalLinear_combineVarLitMapSums,
      evalLinear_map_mul_right]
    grind

/-- The value of the phase-two objective row at any assignment: the signed objective, with every
basic variable read off its row. No hypothesis. -/
theorem value_phase2ObjectiveRow (obj : ObjectiveFunction) (d : Dict) (x : Assignment) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) (d.extend x) := by
  have := foldr_eq_add_evalLinear
    (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj)
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d) { varMapSum := ∅, constant := 0 }
    (fun row => row.value x) (d.extend x) (value_phase2_substitute d x)
  simpa [optimizeFeasibleSystem.phase2ObjectiveRow, DictValue.value, Rat.zero_add] using this

/-- What the variable `v` of the objective contributes to the coefficient of `b`. -/
def contrib (d : Dict) (b : Var) : Assignment := fun v =>
  match d[v]? with
  | some row => coeff row.varMapSum b
  | none => if v = b then 1 else 0

theorem coeff_phase2_substitute (d : Dict) (b v : Var) (c : SimplexNum) (acc : DictValue) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d v c acc).varMapSum b
      = coeff acc.varMapSum b + c * contrib d b v := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.substitute contrib
  cases h : d[v]? with
  | none =>
    simp only
    rw [show (fun new old : SimplexNum => new + old) = (· + ·) from rfl, coeff_insertWith_add]
    split <;> grind
  | some row =>
    simp only
    rw [coeff_combineVarLitMapSums, coeff_map _ (fun c' => c' * c) (by grind)]
    grind

theorem coeff_phase2ObjectiveRow (obj : ObjectiveFunction) (d : Dict) (b : Var) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum b
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) (contrib d b) := by
  have := foldr_eq_add_evalLinear
    (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj)
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d) { varMapSum := ∅, constant := 0 }
    (fun row => coeff row.varMapSum b) (contrib d b) (coeff_phase2_substitute d b)
  simpa [optimizeFeasibleSystem.phase2ObjectiveRow, Rat.zero_add] using this

theorem mem_signedObjective (obj : ObjectiveFunction) (v : Var) :
    v ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj ↔ v ∈ obj.objective := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective
  split
  · exact Iff.rfl
  · exact TreeMap.mem_map

theorem evalLinear_signedObjective (obj : ObjectiveFunction) (x : Assignment) :
    evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
      = if isMax obj then obj.value x else -obj.value x := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective ObjectiveFunction.value
  split
  · rfl
  · exact evalLinear_map_neg _ _

/-- **Fact 1 of Part 6** (`hbasic`): coefficient 0 at every basic variable. Needs `WellFormed`
only. -/
theorem phase2Row_coeff_basic (obj : ObjectiveFunction) (hwf : d.WellFormed) {b : Var}
    (hb : b ∈ d) : coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum b = 0 := by
  have hg : ∀ v, contrib d b v = 0 := fun v => by
    unfold contrib
    cases h : d[v]? with
    | some row => exact hwf v row h b hb
    | none =>
      have : v ≠ b := fun e => not_mem_of_getElem?_eq_none h (e ▸ hb)
      simp [this]
  rw [coeff_phase2ObjectiveRow, evalLinear_congr_of_mem _ (contrib d b) (fun _ => 0)
    (fun v _ => hg v), evalLinear_zero]

/-- **Fact 2 of Part 6** (`hself`): coefficient 0 at the objective variable. Needs that no row
reads it and that the objective does not have it as a key. -/
theorem phase2Row_coeff_objective (obj : ObjectiveFunction)
    (hkey : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum z = 0)
    (hz : z ∉ obj.objective) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum z = 0 := by
  rw [coeff_phase2ObjectiveRow, evalLinear_congr_of_mem _ (contrib d z) (fun _ => 0)
    (fun v hv => ?_), evalLinear_zero]
  have hvz : v ≠ z := fun e => hz (e ▸ (mem_signedObjective obj v).mp hv)
  unfold contrib
  cases h : d[v]? with
  | some row => exact hkey v row h
  | none => simp [hvz]

/-- **Fact 3 of Part 6** (`hvalue`): at a solution of the dictionary without its objective row,
the row has the value of the signed objective. Needs only that the objective does not have the
objective variable as a key. -/
theorem phase2Row_value (obj : ObjectiveFunction) (hz : z ∉ obj.objective) {x : Assignment}
    (hs : Dict.Sat (d.erase z) x) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x := by
  rw [value_phase2ObjectiveRow]
  refine evalLinear_congr_of_mem _ _ _ fun v hv => ?_
  have hvz : v ≠ z := fun e => hz (e ▸ (mem_signedObjective obj v).mp hv)
  cases h : d[v]? with
  | none => exact d.extend_of_getElem?_eq_none x h
  | some row =>
    rw [d.extend_of_getElem?_eq_some x h]
    exact ((Dict.sat_erase_iff d z x).mp hs v row h hvz).symm

end R2

/-! ## R3. Phase two on the real code, from `Represents` -/

section R3

variable {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
  {obj : ObjectiveFunction} {fuel : Nat}

/-- The reported map, read as an assignment, off the objective variable: 0 at a slack or
artificial variable, the basic solution elsewhere. -/
theorem assignmentOf_displayed (obj : ObjectiveFunction) (slack art : List Var) {z v : Var}
    (hvz : v ≠ z) (d' : Dict) :
    assignmentOf ((withoutKeys d' (TreeSet.ofList (slack ++ art))).map
        (optimizeFeasibleSystem.displayResults.valueOf obj z)) v
      = if v ∈ slack ++ art then 0 else d'.extend (fun _ => 0) v := by
  rw [show assignmentOf _ v = _ from coeff_eq_getElem?_getD _ v, TreeMap.getElem?_map,
    getElem?_withoutKeys]
  by_cases hS : v ∈ slack ++ art
  · have : v ∈ (TreeSet.ofList (slack ++ art) : TreeSet Var) := mem_ofList_iff.mpr hS
    simp [this, hS]
  · have : v ∉ (TreeSet.ofList (slack ++ art) : TreeSet Var) := fun hm => hS (mem_ofList_iff.mp hm)
    simp only [this, hS, ↓reduceIte, Dict.extend_zero]
    cases d'[v]? with
    | none => rfl
    | some row => simp [optimizeFeasibleSystem.displayResults.valueOf, hvz]

/-- What `Represents` and "the objective's keys are reserved" give about the real row. -/
theorem rowFacts (h : fs.Represents reserved cs) (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) :
    (∀ v, v ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj →
        v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) ∧
    (∀ b, b ∈ fs.dict →
        coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict).varMapSum b = 0) ∧
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict).varMapSum fs.objectiveVar = 0 ∧
    ∀ x, Dict.Sat (fs.dict.erase fs.objectiveVar) x →
      (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict).value x
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x := by
  have hz : fs.objectiveVar ∉ obj.objective := fun hm =>
    (h.fresh _ (Or.inl (hkeys _ hm))).2.2 rfl
  exact ⟨fun v hv => Or.inl (hkeys v ((mem_signedObjective obj v).mp hv)),
    fun b hb => phase2Row_coeff_basic obj h.feasible.wellFormed hb,
    phase2Row_coeff_objective obj h.objective_not_key hz,
    fun x hs => phase2Row_value obj hz hs⟩

/-- **Phase two, "optimal"**, in the shape the assembly asks for (`PhaseShape.optimal`). -/
theorem phaseTwo_optimal (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y : Assignment, (∀ v, 0 ≤ y v) → (∀ c ∈ cs, c.Holds y) → obj.NoWorse (assignmentOf m) y := by
  obtain ⟨hkeys', hbasic, hself, hvalue⟩ := rowFacts h hkeys
  unfold optimizeFeasibleSystem at hrun
  obtain ⟨mres, hsp, hrest⟩ := bind_eq_ok.mp hrun
  cases mres with
  | none => simp at hrest
  | some d' =>
    have hm : m = (withoutKeys d' (TreeSet.ofList (fs.slackVars ++ fs.artificialVars))).map
        (optimizeFeasibleSystem.displayResults.valueOf obj fs.objectiveVar) := by
      simp only [optimizeFeasibleSystem.displayResults, pure_eq_ok,
        OptimisationOutcome.optimal.injEq] at hrest
      exact hrest.symm
    obtain ⟨hcs, hnn, hbest⟩ := consumer_optimal h hkeys' hbasic hself hvalue hsp
    have hagree : ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar →
        assignmentOf m v = d'.extend (fun _ => 0) v := fun v h1 h2 h3 => by
      rw [hm, assignmentOf_displayed obj _ _ h3]
      simp [h1, h2]
    refine ⟨fun c hc => ?_, fun v hv => ?_, fun y hy0 hyc => ?_⟩
    · refine (PolyConstraint.holds_congr fun v hv => ?_).mpr (hcs c hc)
      obtain ⟨h1, h2, h3⟩ := h.fresh v (Or.inr ⟨c, hc, hv⟩)
      exact hagree v h1 h2 h3
    · rw [hm, assignmentOf_displayed obj _ _ hv]
      split
      · exact Rat.le_refl
      · exact hnn v hv
    · have hval : obj.value (assignmentOf m) = obj.value (d'.extend (fun _ => 0)) :=
        evalLinear_congr_of_mem _ _ _ fun v hv => by
          obtain ⟨h1, h2, h3⟩ := h.fresh v (Or.inl (hkeys v hv))
          exact hagree v h1 h2 h3
      have hb := hbest y ⟨hy0, hyc⟩
      rw [evalLinear_signedObjective, evalLinear_signedObjective, ← hval] at hb
      cases obj <;> simp [ObjectiveFunction.NoWorse, isMax] at hb ⊢ <;> grind

/-- **Phase two, "unbounded"**, in the shape the assembly asks for (`PhaseShape.unbounded`). -/
theorem phaseTwo_unbounded (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound := by
  obtain ⟨hkeys', hbasic, hself, hvalue⟩ := rowFacts h hkeys
  unfold optimizeFeasibleSystem at hrun
  obtain ⟨mres, hsp, hrest⟩ := bind_eq_ok.mp hrun
  cases mres with
  | some d' => simp [optimizeFeasibleSystem.displayResults] at hrest
  | none =>
    obtain ⟨y, hcs, hnn, hlt⟩ :=
      consumer_unbounded h hbasic hself hvalue hsp (if isMax obj then bound else -bound)
    -- the objective variable has no sign condition in `y`; set it to 0
    refine ⟨fun v => if v = fs.objectiveVar then 0 else y v, fun v => ?_, fun c hc => ?_, ?_⟩
    · by_cases hv : v = fs.objectiveVar
      · simp [hv]
      · simp only [hv, ↓reduceIte]; exact hnn v hv
    · refine (PolyConstraint.holds_congr fun v hv => ?_).mpr (hcs c hc)
      have h3 := (h.fresh v (Or.inr ⟨c, hc, hv⟩)).2.2
      simp [h3]
    · have hval : obj.value (fun v => if v = fs.objectiveVar then 0 else y v) = obj.value y :=
        evalLinear_congr_of_mem _ _ _ fun v hv => by
          have h3 := (h.fresh v (Or.inl (hkeys v hv))).2.2
          simp [h3]
      rw [evalLinear_signedObjective] at hlt
      cases obj <;> simp [ObjectiveFunction.Beats, isMax, hval] at hlt ⊢ <;> grind

end R3

/-! ## R4. The assembly's `PhaseShape`

Copied from `lean-transforms/docs/process/proof-transforms/review-scratch/Bridge.lean`. -/

structure PhaseShape (Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop) : Prop where
  none : ∀ fuel reserved cs, findFeasibleSolutionReserving fuel reserved cs = .ok none →
    ∀ y : Assignment, (∀ v, 0 ≤ y v) → ¬ ∀ c ∈ cs, c.Holds y
  some : ∀ fuel reserved cs fs, findFeasibleSolutionReserving fuel reserved cs = .ok (some fs) →
    Good reserved cs fs
  fresh : ∀ reserved cs fs, Good reserved cs fs →
    ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) → v ≠ fs.objectiveVar
  feasible : ∀ reserved cs fs, Good reserved cs fs →
    ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y
  optimal : ∀ fuel reserved cs fs obj m, Good reserved cs fs →
    (∀ v ∈ obj.objective, v ∈ reserved) →
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) →
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y : Assignment, (∀ v, 0 ≤ y v) → (∀ c ∈ cs, c.Holds y) → obj.NoWorse (assignmentOf m) y
  unbounded : ∀ fuel reserved cs fs obj, Good reserved cs fs →
    (∀ v ∈ obj.objective, v ∈ reserved) →
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded →
    ∀ bound, ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound

/-- **All six fields**, with `Good := fun r cs fs => fs.Represents r cs`: the first four from
the plan's main theorems, the last two from `Represents` and the real phase-two code. -/
theorem phaseShape : PhaseShape (fun r cs fs => fs.Represents r cs) where
  none := fun _ _ _ h y hy0 hyc => real_none h y ⟨hy0, hyc⟩
  some := fun _ _ _ _ h => real_some h
  fresh := fun _ _ _ hg v hv => (hg.fresh v hv).2.2
  feasible := fun _ _ _ hg => hg.exists_nonnegSolution
  optimal := fun _ _ _ _ _ _ hg hkeys hrun => phaseTwo_optimal hg hkeys hrun
  unbounded := fun _ _ _ _ _ hg hkeys hrun => phaseTwo_unbounded hg hkeys hrun

/-! ## R5. The error theorem, for termination

`Terminates` asks for one amount of fuel with which the solver answers. Phase one spends fuel
in one call of `simplexPivot`. "The only error is `.outOfFuel`" does not say that phase one
answers when that call does; these do. -/

section R5

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem}

/-- The plan's `phaseOneFinish_error` with what its proof already has: the error is the error of
the one call of `simplexPivot`. Same proof, one more line. -/
theorem phaseOneFinish_error' (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel := by
  cases he : start.artificialVars.isEmpty with
  | true =>
    unfold phaseOneFinish at hrun
    simp only [he, ↓reduceIte] at hrun
    cases hrun
  | false =>
    cases hsp : simplexPivot fuel start.objectiveVar (phase1System start) with
    | error e =>
      unfold phaseOneFinish at hrun
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hrun
      rw [show start.dict.insert start.objectiveVar
          (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
          = phase1System start from rfl, hsp] at hrun
      cases hrun
      have := simplexPivot_error h.feasible_phase1System TreeMap.mem_insert_self hsp
      exact ⟨this, this ▸ rfl⟩
    | ok m =>
      exact absurd (phaseOneFinish_error h hrun ▸ hrun) (by
        intro hrun'
        -- with the call answering, `phaseOneFinish` does not report `.outOfFuel`: redo the cases
        cases m with
        | none => exact (h.not_unbounded hsp).elim
        | some d₂ =>
          obtain ⟨rowz, hz, hsat₂, hle, hneg, hzero⟩ := h.verdict hsp
          rw [phaseOneFinish_of_some he hsp hz] at hrun'
          by_cases hc : rowz.constant = 0
          · rw [ite_eq_left hc, removeArtificialBasics_eq] at hrun'
            obtain ⟨d₃, hd₃, -, -⟩ := foldlM_removeBasic h.objective_not_artificial (hzero hc)
            rw [hd₃, ok_bind, pure_eq, ok_bind] at hrun'
            cases hrun'
          · rw [ite_eq_right hc, ite_eq_left (Rat.lt_of_le_of_ne hle hc)] at hrun'
            cases hrun')

/-- A dictionary that is feasible and has its objective row, for the cases where phase one
makes no call of `simplexPivot`. -/
theorem feasible_dummy : Dict.Feasible 0 ((∅ : Dict).insert 0 { varMapSum := ∅, constant := 0 }) ∧
    0 ∈ ((∅ : Dict).insert 0 { varMapSum := ∅, constant := 0 }) := by
  refine ⟨⟨fun v row hrow b _ => ?_, fun v row hrow hv => ?_⟩, TreeMap.mem_insert_self⟩
  · rw [TreeMap.getElem?_insert] at hrow
    by_cases h0 : 0 = v
    · simp [h0] at hrow; rw [← hrow]; exact coeff_empty b
    · simp [h0] at hrow
  · rw [TreeMap.getElem?_insert] at hrow
    by_cases h0 : 0 = v
    · exact absurd h0.symm hv
    · simp [h0] at hrow

/-- **The form termination needs, with no helper definition in the statement.** For every
problem there is one feasible dictionary with its objective row, fixed before the fuel is
chosen, such that phase one answers with every fuel with which `simplexPivot` answers on it. -/
theorem exists_dict_findFeasibleSolutionReserving_ok (reserved : TreeSet Var)
    (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · obtain ⟨start, hstart⟩ := phaseOneStart_ok simplifyFacts reserved cs
    have hspec := phaseOneStart_spec simplifyFacts hcs hstart
    refine ⟨start.objectiveVar, phase1System start, hspec.feasible_phase1System,
      TreeMap.mem_insert_self, fun fuel ⟨r, hr⟩ => ?_⟩
    rw [findFeasibleSolutionReserving_eq_of_nil hcs, runPhaseOne_eq, hstart, ok_bind]
    cases hfin : phaseOneFinish fuel start with
    | ok o => exact ⟨o, rfl⟩
    | error err =>
      have := (phaseOneFinish_error' hspec hfin).2
      rw [hr] at this
      cases this
  · exact ⟨0, _, feasible_dummy.1, feasible_dummy.2, fun fuel _ =>
      ⟨none, findFeasibleSolutionReserving_eq_of_ne_nil hcs⟩⟩

/-- The use: from "`simplexPivot` stops on a feasible dictionary that has its objective row"
(Bland; not proved by anyone yet, a hypothesis here) phase one answers with some fuel. -/
theorem phaseOne_terminates
    (hBland : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d → ∃ fuel r, simplexPivot fuel z d = .ok r)
    (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ fuel o, findFeasibleSolutionReserving fuel reserved cs = .ok o := by
  obtain ⟨z, d, hf, hz, hok⟩ := exists_dict_findFeasibleSolutionReserving_ok reserved cs
  obtain ⟨fuel, r, hr⟩ := hBland z d hf hz
  exact ⟨fuel, hok fuel ⟨r, hr⟩⟩

/-- Why the plan's form is not enough on its own: a fueled function that never answers
satisfies "the only error is `.outOfFuel`". -/
example : ∃ f : Nat → Except SolverError (Option FeasibleSystem),
    (∀ fuel err, f fuel = .error err → err = .outOfFuel) ∧ ∀ fuel o, f fuel ≠ .ok o :=
  ⟨fun _ => .error .outOfFuel, fun _ _ h => (Except.error.inj h).symm, fun _ _ h => nomatch h⟩

end R5

end Linear.Simplex

open Linear.Simplex in
#print axioms simplifyFacts
open Linear.Simplex in
#print axioms real_none
open Linear.Simplex in
#print axioms real_some
open Linear.Simplex in
#print axioms real_error
open Linear.Simplex in
#print axioms phaseShape
open Linear.Simplex in
#print axioms exists_dict_findFeasibleSolutionReserving_ok
open Linear.Simplex in
#print axioms phaseOne_terminates
