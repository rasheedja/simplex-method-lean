import Lean
import Linear

set_option autoImplicit false

/-! # Phase two: `optimizeFeasibleSystem` gives true answers

Scratch for `Proofs/PhaseTwo.lean` (and one lemma for `Proofs/LinearExpr.lean`). Scratch
style. -/

namespace Linear.Simplex

open Std

universe u

/-! ## For `Proofs/LinearExpr.lean`: a fold over an expression keeps an invariant -/

/-- A `foldr` over an expression keeps every invariant that each step keeps. The step is given
the entry it handles, so the invariant may depend on which variables the expression has. The
companion of `foldr_eq_add_evalLinear` for a property that is not a sum. -/
theorem foldr_induction {σ : Type u} (expr : VarLitMapSum) (step : Var → SimplexNum → σ → σ)
    (init : σ) (P : σ → Prop) (h0 : P init)
    (hstep : ∀ v c acc, expr[v]? = some c → P acc → P (step v c acc)) :
    P (expr.foldr step init) := by
  rw [TreeMap.foldr_eq_foldr_toList]
  have key : ∀ l : List (Var × SimplexNum), (∀ p ∈ l, expr[p.1]? = some p.2) →
      P (l.foldr (fun p acc => step p.1 p.2 acc) init) := by
    intro l
    induction l with
    | nil => exact fun _ => h0
    | cons p l ih =>
      intro hl
      exact hstep p.1 p.2 _ (hl p List.mem_cons_self)
        (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  exact key _ fun p hp => TreeMap.mem_toList_iff_getElem?_eq_some.mp hp

/-! ## The sign-normalised objective -/

section SignedObjective

/-- The sign-normalised objective has the keys of the objective. -/
theorem mem_signedObjective (obj : ObjectiveFunction) (v : Var) :
    v ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj ↔ v ∈ obj.objective := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective
  split
  · exact Iff.rfl
  · exact TreeMap.mem_map

/-- Its value: the objective's for a maximisation, minus the objective's for a minimisation.
So maximising it is optimising the objective in its own direction. -/
theorem evalLinear_signedObjective (obj : ObjectiveFunction) (x : Assignment) :
    evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
      = if isMax obj then obj.value x else -obj.value x := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective ObjectiveFunction.value
  split
  · rfl
  · exact evalLinear_map_neg _ _

end SignedObjective

/-! ## The phase-two objective row -/

section ObjectiveRow

variable {d : Dict} {z b : Var} {obj : ObjectiveFunction}

/-- One step of the fold: the value of the row grows by the term's coefficient times the value
of its variable, read through the dictionary. -/
theorem value_phase2ObjectiveRow_substitute (d : Dict) (x : Assignment) (v : Var)
    (c : SimplexNum) (acc : DictValue) :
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

/-- **The value of the phase-two objective row** at any assignment: the sign-normalised
objective, with every basic variable read off its row. No hypothesis. -/
theorem value_phase2ObjectiveRow (obj : ObjectiveFunction) (d : Dict) (x : Assignment) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) (d.extend x) := by
  have := foldr_eq_add_evalLinear
    (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj)
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d) { varMapSum := ∅, constant := 0 }
    (fun row => row.value x) (d.extend x) (value_phase2ObjectiveRow_substitute d x)
  simpa [optimizeFeasibleSystem.phase2ObjectiveRow, DictValue.value, Rat.zero_add] using this

/-- **At a solution of the other rows the row has the objective's value.** The objective must
not have `z` as a key: the row of `z` in `d`, if there is one, is not among the equations `x`
solves. -/
theorem value_phase2ObjectiveRow_of_sat (obj : ObjectiveFunction) (hz : z ∉ obj.objective)
    {x : Assignment} (hs : Dict.Sat (d.erase z) x) :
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

/-- **The row does not read `b`** when no row of the dictionary reads `b` and `b` is basic or
is not a key of the objective. Both uses: `b` basic in a well-formed dictionary, and `b` the
objective variable. -/
theorem coeff_phase2ObjectiveRow_eq_zero (obj : ObjectiveFunction)
    (hrow : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum b = 0)
    (hb : b ∈ d ∨ b ∉ obj.objective) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum b = 0 := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow
  refine foldr_induction _ _ _ (fun acc : DictValue => coeff acc.varMapSum b = 0) (coeff_empty b)
    fun v c acc hv hacc => ?_
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.substitute
  cases h : d[v]? with
  | none =>
    have hvb : v ≠ b := by
      rcases hb with hb | hb
      · exact fun e => not_mem_of_getElem?_eq_none h (e ▸ hb)
      · exact fun e => hb (e ▸ (mem_signedObjective obj v).mp (mem_of_getElem?_eq_some hv))
    simp only
    rw [show (fun new old : SimplexNum => new + old) = (· + ·) from rfl, coeff_insertWith_add,
      hacc]
    simp only [hvb, ↓reduceIte]
    exact Rat.add_zero 0
  | some row =>
    simp only
    rw [coeff_combineVarLitMapSums, coeff_map _ (fun c' => c' * c) (by grind), hacc, hrow v row h]
    grind

end ObjectiveRow

/-! ## The dictionary phase two starts on -/

section Start

variable {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
  {obj : ObjectiveFunction}

/-- An objective whose keys are reserved or are keys of a constraint does not have the
objective variable as a key. -/
theorem FeasibleSystem.Represents.objectiveVar_not_mem (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) : fs.objectiveVar ∉ obj.objective :=
  fun hm => (h.fresh _ (hkeys _ hm)).2.2 rfl

/-- **The dictionary phase two starts on is feasible.** It has its objective row, by
`TreeMap.mem_insert_self`. -/
theorem FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
    (h : fs.Represents reserved cs) (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    Dict.Feasible fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) :=
  h.feasible.insert_objective
    (fun b hb => coeff_phase2ObjectiveRow_eq_zero obj
      (fun v row hv => h.feasible.wellFormed v row hv b hb) (Or.inl hb))
    (coeff_phase2ObjectiveRow_eq_zero obj h.coeff_objective_eq_zero
      (Or.inr (h.objectiveVar_not_mem hkeys)))
    h.coeff_objective_eq_zero

/-- **From the dictionary to the problem.** A feasible point of the dictionary phase two starts
on satisfies the constraints, and its objective variable holds the value of the sign-normalised
objective. -/
theorem FeasibleSystem.Represents.holds_of_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {x : Assignment}
    (hx : Dict.FeasiblePoint fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) x) :
    (∀ c ∈ cs, c.Holds x) ∧
      x fs.objectiveVar
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x := by
  obtain ⟨hz, hs⟩ := (Dict.sat_insert_iff _ _ _ _).mp hx.sat
  exact ⟨h.restrict x ⟨hs, fun v hv => hx.nonneg hv⟩,
    hz.trans (value_phase2ObjectiveRow_of_sat obj (h.objectiveVar_not_mem hkeys) hs)⟩

/-- **From the problem to the dictionary.** Every solution of the problem is, off the fresh
ids, a feasible point of the dictionary phase two starts on, whose objective variable holds the
value of the sign-normalised objective at the solution. -/
theorem FeasibleSystem.Represents.exists_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {y : Assignment} (hy : NonnegSolution cs y) :
    ∃ x, Dict.FeasiblePoint fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) x ∧
      x fs.objectiveVar
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) y := by
  obtain ⟨x₀, hx₀, hagree⟩ := h.extend y hy
  have hz := h.objectiveVar_not_mem hkeys
  have hself : coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict).varMapSum
      fs.objectiveVar = 0 :=
    coeff_phase2ObjectiveRow_eq_zero obj h.coeff_objective_eq_zero (Or.inr hz)
  have hobj : evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x₀
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) y :=
    evalLinear_congr_of_mem _ x₀ y fun v hv => by
      obtain ⟨h1, h2, h3⟩ := h.fresh v (hkeys v ((mem_signedObjective obj v).mp hv))
      exact hagree v h1 h2 h3
  refine ⟨fun v => if v = fs.objectiveVar
      then (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict).value x₀ else x₀ v,
    ⟨?_, fun v hv => ?_⟩, ?_⟩
  · rw [Dict.sat_insert_iff]
    refine ⟨?_, (Dict.sat_erase_iff _ _ _).mpr fun w r hw hwz => ?_⟩
    · rw [DictValue.value_update_of_coeff_eq_zero _ x₀ _ _ hself]
      simp only [↓reduceIte]
    · rw [DictValue.value_update_of_coeff_eq_zero r x₀ _ _ (h.coeff_objective_eq_zero w r hw)]
      simp only [hwz, ↓reduceIte]
      exact (Dict.sat_erase_iff _ _ _).mp hx₀.sat w r hw hwz
  · simp only [hv, ↓reduceIte]
    exact hx₀.nonneg hv
  · simp only [↓reduceIte]
    rw [value_phase2ObjectiveRow_of_sat obj hz hx₀.sat, hobj]

end Start

/-! ## `displayResults` -/

section Display

/-- **What `displayResults` reports**, read as an assignment off the objective variable: 0 at
a slack or artificial variable, the basic solution elsewhere. At the objective variable the
map holds the objective value with its sign restored; no statement needs it. -/
theorem exists_displayResults_eq_optimal (obj : ObjectiveFunction) (slack art : List Var)
    (z : Var) (d : Dict) :
    ∃ m, optimizeFeasibleSystem.displayResults obj slack art z d = .optimal m ∧
      ∀ v, v ≠ z →
        assignmentOf m v = if v ∈ slack ∨ v ∈ art then 0 else d.extend (fun _ => 0) v := by
  refine ⟨_, rfl, fun v hvz => ?_⟩
  rw [show assignmentOf _ v = _ from coeff_eq_getElem?_getD _ v, TreeMap.getElem?_map,
    getElem?_withoutKeys]
  by_cases hS : v ∈ slack ∨ v ∈ art
  · have : v ∈ (TreeSet.ofList (slack ++ art) : TreeSet Var) :=
      mem_ofList_iff.mpr (List.mem_append.mpr hS)
    simp [this, hS]
  · have : v ∉ (TreeSet.ofList (slack ++ art) : TreeSet Var) :=
      fun hm => hS (List.mem_append.mp (mem_ofList_iff.mp hm))
    simp only [this, hS, ↓reduceIte, Dict.extend_zero]
    cases d[v]? with
    | none => rfl
    | some row => simp [optimizeFeasibleSystem.displayResults.valueOf, hvz]

end Display

/-! ## `optimizeFeasibleSystem`, taken apart -/

section Inversion

variable {fuel : Nat} {obj : ObjectiveFunction} {fs : FeasibleSystem}

/-- "Unbounded" is the answer `none` of the one run of `simplexPivot`. -/
theorem optimizeFeasibleSystem_eq_ok_unbounded :
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded ↔
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .ok none := by
  unfold optimizeFeasibleSystem
  constructor
  · intro h
    obtain ⟨r, hr, hrest⟩ := bind_eq_ok.mp h
    cases r with
    | none => exact hr
    | some d' => simp [optimizeFeasibleSystem.displayResults] at hrest
  · intro h
    rw [h]
    rfl

/-- "Optimal" is the answer `some d'` of the one run of `simplexPivot`, displayed. -/
theorem optimizeFeasibleSystem_eq_ok_optimal {m : VarLitMap} :
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) ↔
      ∃ d', simplexPivot fuel fs.objectiveVar
          (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
          = .ok (some d') ∧
        optimizeFeasibleSystem.displayResults obj fs.slackVars fs.artificialVars fs.objectiveVar d'
          = .optimal m := by
  unfold optimizeFeasibleSystem
  constructor
  · intro h
    obtain ⟨r, hr, hrest⟩ := bind_eq_ok.mp h
    cases r with
    | none => simp at hrest
    | some d' => exact ⟨d', hr, pure_eq_ok.mp hrest⟩
  · rintro ⟨d', hr, hd⟩
    rw [hr, ← hd]
    rfl

/-- Phase two answers whenever its one run of `simplexPivot` answers: it adds no failure. -/
theorem optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok {r : Option Dict}
    (h : simplexPivot fuel fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
      = .ok r) :
    ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o := by
  unfold optimizeFeasibleSystem
  rw [h]
  cases r with
  | none => exact ⟨_, rfl⟩
  | some d' => exact ⟨_, rfl⟩

/-- An error of phase two is the error of its one run of `simplexPivot`. Phase two has no
`.impossible` site of its own. -/
theorem optimizeFeasibleSystem_eq_error {err : SolverError} :
    optimizeFeasibleSystem fuel obj fs = .error err ↔
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .error err := by
  unfold optimizeFeasibleSystem
  constructor
  · intro h
    rcases bind_eq_error.mp h with h | ⟨r, -, hr⟩
    · exact h
    · cases r <;> cases hr
  · intro h
    rw [h]
    rfl

end Inversion

/-! ## The main theorems -/

section Main

variable {fuel : Nat} {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
  {obj : ObjectiveFunction}

/-- **"Optimal" is true.** The reported map, read as an assignment, satisfies the constraints,
is non-negative at every variable but the objective variable, and is no worse for the objective
than every solution of the problem. -/
theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y := by
  obtain ⟨d', hsp, hdisp⟩ := optimizeFeasibleSystem_eq_ok_optimal.mp hrun
  obtain ⟨m', hm', hread⟩ := exists_displayResults_eq_optimal obj fs.slackVars fs.artificialVars
    fs.objectiveVar d'
  obtain rfl : m' = m := OptimisationOutcome.optimal.inj (hm'.symm.trans hdisp)
  obtain ⟨rowz', -, -, -, hpoint, hval, hbound⟩ :=
    simplexPivot_optimal (h.feasible_insert_phase2ObjectiveRow hkeys) hsp
  obtain ⟨hcs, hz⟩ := h.holds_of_feasiblePoint_phase2 hkeys hpoint
  have hagree : ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar →
      assignmentOf m' v = d'.extend (fun _ => 0) v := fun v h1 h2 h3 => by
    rw [hread v h3]
    simp [h1, h2]
  refine ⟨fun c hc => ?_, fun v hv => ?_, fun y hy => ?_⟩
  · refine (holds_congr c _ _ fun v hv => ?_).mpr (hcs c hc)
    obtain ⟨h1, h2, h3⟩ := h.fresh v (Or.inr ⟨c, hc, hv⟩)
    exact hagree v h1 h2 h3
  · rw [hread v hv]
    split
    · exact Rat.le_refl
    · exact hpoint.nonneg hv
  · have hvalm : obj.value (assignmentOf m') = obj.value (d'.extend (fun _ => 0)) :=
      evalLinear_congr_of_mem _ _ _ fun v hv => by
        obtain ⟨h1, h2, h3⟩ := h.fresh v (hkeys v hv)
        exact hagree v h1 h2 h3
    obtain ⟨x, hx, hxz⟩ := h.exists_feasiblePoint_phase2 hkeys hy
    have hb := hbound x hx
    rw [hxz, ← hval, hz, evalLinear_signedObjective, evalLinear_signedObjective, ← hvalm] at hb
    rw [noWorse_iff]
    split <;> simp_all <;> grind

/-- **"Unbounded" is true.** Solutions of the problem beat every bound. -/
theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound := by
  have hsp := optimizeFeasibleSystem_eq_ok_unbounded.mp hrun
  obtain ⟨y, hy, hlt⟩ := simplexPivot_unbounded (h.feasible_insert_phase2ObjectiveRow hkeys) hsp
    (if isMax obj then bound else -bound)
  obtain ⟨hcs, hz⟩ := h.holds_of_feasiblePoint_phase2 hkeys hy
  -- the objective variable has no sign condition in `y`; set it to 0
  refine ⟨fun v => if v = fs.objectiveVar then 0 else y v, ⟨fun v => ?_, fun c hc => ?_⟩, ?_⟩
  · by_cases hv : v = fs.objectiveVar
    · simp [hv]
    · simp only [hv, ↓reduceIte]; exact hy.nonneg hv
  · refine (holds_congr c _ _ fun v hv => ?_).mpr (hcs c hc)
    have h3 := (h.fresh v (Or.inr ⟨c, hc, hv⟩)).2.2
    simp [h3]
  · have hval : obj.value (fun v => if v = fs.objectiveVar then 0 else y v) = obj.value y :=
      evalLinear_congr_of_mem _ _ _ fun v hv => by
        have h3 := (h.fresh v (hkeys v hv)).2.2
        simp [h3]
    rw [hz, evalLinear_signedObjective] at hlt
    rw [beats_iff, hval]
    split <;> simp_all <;> grind

/-- **The only error of phase two is running out of fuel.** -/
theorem optimizeFeasibleSystem_error (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel :=
  simplexPivot_error (h.feasible_insert_phase2ObjectiveRow hkeys) TreeMap.mem_insert_self
    (optimizeFeasibleSystem_eq_error.mp hrun)

/-- **The form termination needs.** Phase two answers with every fuel with which its one run
of `simplexPivot` answers. The dictionary of that run is feasible, has its objective row, and
is fixed by the feasible system and the objective before the fuel is chosen. -/
theorem exists_dict_optimizeFeasibleSystem_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o :=
  ⟨fs.objectiveVar, _, h.feasible_insert_phase2ObjectiveRow hkeys, TreeMap.mem_insert_self,
    fun _ ⟨_, hr⟩ => optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok hr⟩

end Main

/-! ## `optimizeAllObjectives`: one result per objective pair -/

section AllObjectives

variable {fuel : Nat} {vars : TreeSet Var} {ts : List VarTransform} {fs : FeasibleSystem}
  {pairs : List (ObjectiveFunction × ObjectiveFunction)} {rs : List ObjectiveResult}

/-- One result, traced back: the original objective of the pair, and the outcome of phase two
for the transformed objective, postprocessed. -/
theorem optimizeOne_eq_ok {pair : ObjectiveFunction × ObjectiveFunction} {r : ObjectiveResult} :
    optimizeAllObjectives.optimizeOne fuel vars ts fs pair = .ok r ↔
      ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
        r = { objectiveFunction := pair.1, outcome := postprocess vars ts outcome } := by
  obtain ⟨obj, tObj⟩ := pair
  unfold optimizeAllObjectives.optimizeOne
  constructor
  · intro h
    obtain ⟨outcome, ho, hr⟩ := bind_eq_ok.mp h
    exact ⟨outcome, ho, (pure_eq_ok.mp hr).symm⟩
  · rintro ⟨outcome, ho, rfl⟩
    dsimp only at ho ⊢
    rw [ho]
    rfl

/-- Every result of a successful run comes from one of the pairs. -/
theorem exists_of_mem_of_optimizeAllObjectives_eq_ok
    (h : optimizeAllObjectives fuel vars ts fs pairs = .ok rs) {r : ObjectiveResult}
    (hr : r ∈ rs) :
    ∃ pair ∈ pairs, ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
      r = { objectiveFunction := pair.1, outcome := postprocess vars ts outcome } := by
  unfold optimizeAllObjectives at h
  obtain ⟨pair, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok h hr
  exact ⟨pair, hpair, optimizeOne_eq_ok.mp hone⟩

/-- The results of a successful run carry the original objectives of the pairs, in order. -/
theorem map_objectiveFunction_of_optimizeAllObjectives_eq_ok
    (h : optimizeAllObjectives fuel vars ts fs pairs = .ok rs) :
    rs.map (·.objectiveFunction) = pairs.map Prod.fst := by
  unfold optimizeAllObjectives at h
  exact map_of_mapM_eq_ok (g := (·.objectiveFunction)) (g' := Prod.fst)
    (fun pair r hr => by
      obtain ⟨outcome, -, rfl⟩ := optimizeOne_eq_ok.mp hr
      rfl) h

/-- The run answers when phase two answers for every pair, all with the same fuel. -/
theorem optimizeAllObjectives_eq_ok_of_forall
    (h : ∀ pair ∈ pairs, ∃ o, optimizeFeasibleSystem fuel pair.2 fs = .ok o) :
    ∃ rs, optimizeAllObjectives fuel vars ts fs pairs = .ok rs := by
  unfold optimizeAllObjectives
  exact mapM_eq_ok_of_forall fun pair hpair =>
    let ⟨o, ho⟩ := h pair hpair
    ⟨_, optimizeOne_eq_ok.mpr ⟨o, ho, rfl⟩⟩

/-- An error of the run is the error of phase two for one of the pairs. -/
theorem exists_of_optimizeAllObjectives_eq_error {err : SolverError}
    (h : optimizeAllObjectives fuel vars ts fs pairs = .error err) :
    ∃ pair ∈ pairs, optimizeFeasibleSystem fuel pair.2 fs = .error err := by
  unfold optimizeAllObjectives at h
  obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_mapM_eq_error h
  refine ⟨(obj, tObj), hpair, ?_⟩
  unfold optimizeAllObjectives.optimizeOne at hone
  rcases bind_eq_error.mp hone with hone | ⟨outcome, -, hone⟩
  · exact hone
  · cases hone

end AllObjectives

end Linear.Simplex

/-! # The assembly: `solve` is sound

Scratch for `Proofs/Sound.lean`. Scratch style. -/

namespace Linear.Simplex

open Std

/-! ## `twoPhaseSimplex`, taken apart -/

section TakenApart

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

/-- **`twoPhaseSimplex`, taken apart.** With the three results of `preprocess` named, a run
answers in exactly two ways: phase one says "infeasible", or phase one gives a feasible system
and every objective pair is optimised over it. The set of reserved ids is fixed by the problem
before the fuel is chosen, and it holds every key of every transformed objective. A run fails
exactly when phase one fails or the optimisation of the objective pairs does. This is the only
place where `twoPhaseSimplex` is unfolded. -/
theorem exists_reserved_twoPhaseSimplex_iff
    (hpre : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    ∃ reserved : TreeSet Var, (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      (∀ (fuel : Nat) (result : SimplexResult),
        twoPhaseSimplex fuel dm objs cs = .ok result ↔
          (findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
            result = { feasibleSystem := none, objectiveResults := [] }) ∨
          ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
            optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
            result = { feasibleSystem := some fs, objectiveResults := rs }) ∧
      ∀ (fuel : Nat) (err : SolverError),
        twoPhaseSimplex fuel dm objs cs = .error err ↔
          findFeasibleSolutionReserving fuel reserved tCs = .error err ∨
          ∃ fs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
            optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs)
              = .error err := by
  refine ⟨unions (tObjs.map (fun obj => keysSet obj.objective)) ∪
      TreeSet.ofList (ts.filterMap (fun
        | .fix fixedVar _ => some fixedVar
        | _ => none)), fun o ho v hv => ?_, fun fuel result => ?_, fun fuel err => ?_⟩
  · rw [TreeSet.mem_union_iff]
    exact Or.inl ((mem_unions_map _ _ v).mpr ⟨o, ho, (mem_keysSet _ v).mpr hv⟩)
  · unfold twoPhaseSimplex
    dsimp only
    rw [hpre]
    dsimp only
    constructor
    · intro h
      obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
      cases mfs with
      | none => exact Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩
      | some fs =>
        obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
        exact Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩
    · rintro (⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩)
      · exact bind_eq_ok.mpr ⟨none, hfs, rfl⟩
      · exact bind_eq_ok.mpr ⟨some fs, hfs, bind_eq_ok.mpr ⟨rs, hrs, rfl⟩⟩
  · unfold twoPhaseSimplex
    dsimp only
    rw [hpre]
    dsimp only
    constructor
    · intro h
      rcases bind_eq_error.mp h with hfs | ⟨mfs, hfs, hrest⟩
      · exact Or.inl hfs
      · cases mfs with
        | none => cases hrest
        | some fs =>
          rcases bind_eq_error.mp hrest with hrs | ⟨rs, -, hres⟩
          · exact Or.inr ⟨fs, hfs, hrs⟩
          · cases hres
    · rintro (hfs | ⟨fs, hfs, hrs⟩)
      · exact bind_eq_error.mpr (Or.inl hfs)
      · exact bind_eq_error.mpr (Or.inr ⟨some fs, hfs, bind_eq_error.mpr (Or.inl hrs)⟩)

end TakenApart

/-! ## The phases, in the terms of the transformed problem

The phases speak of solutions that are non-negative at every variable. The transport theorems
of `Proofs/Preprocess.lean` ask for `FeasibleNonneg`, `IsOptimalNonneg` and
`IsUnboundedNonneg`. The bridge lemmas of `Proofs/Nonneg.lean` go between the two. -/

section Phases

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint} {fs : FeasibleSystem}
  {objs : List ObjectiveFunction} {obj : ObjectiveFunction}

/-- Phase one's "infeasible": the transformed problem has no feasible point, whatever the
objectives. -/
theorem not_feasibleNonneg_of_findFeasibleSolutionReserving_eq_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (objs : List ObjectiveFunction)
    (y : Assignment) : ¬ FeasibleNonneg objs cs y := fun hy =>
  let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
  findFeasibleSolutionReserving_none h y' ⟨h0, hcs⟩

/-- Phase one's "feasible": the transformed problem has a feasible point, whatever the
objectives. -/
theorem FeasibleSystem.Represents.exists_feasibleNonneg (h : fs.Represents reserved cs)
    (objs : List ObjectiveFunction) : ∃ y, FeasibleNonneg objs cs y :=
  let ⟨y, h0, hcs⟩ := h.exists_nonnegSolution
  ⟨y, feasibleNonneg_of_nonneg hcs h0⟩

/-- Phase two's "optimal": the reported point is optimal for the transformed problem. Every
objective of the list has to have reserved keys, so that none mentions the objective variable,
at which the reported point may be negative. -/
theorem isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hres : ∀ o ∈ objs, ∀ v, v ∈ o.objective → v ∈ reserved) (hobj : obj ∈ objs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    IsOptimalNonneg objs cs obj (assignmentOf m) := by
  obtain ⟨hcs, h0, hbest⟩ := optimizeFeasibleSystem_optimal h (fun v hv => Or.inl (hres obj hobj v hv)) hrun
  have hz : ¬ Mentions objs cs fs.objectiveVar := by
    rintro (⟨o, ho, hv⟩ | hc)
    · exact (h.fresh _ (Or.inl (hres o ho _ hv))).2.2 rfl
    · exact (h.fresh _ (Or.inr hc)).2.2 rfl
  exact isOptimalNonneg_of_forall_nonneg hobj (feasibleNonneg_of_nonneg_of_ne hz hcs h0)
    fun y' h0' hcs' => hbest y' ⟨h0', hcs'⟩

/-- Phase two's "unbounded": the transformed problem is unbounded for the objective. -/
theorem isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (objs : List ObjectiveFunction) :
    IsUnboundedNonneg objs cs obj :=
  isUnboundedNonneg_of_forall_exists_nonneg fun bound =>
    let ⟨y, ⟨h0, hcs⟩, hbeat⟩ := optimizeFeasibleSystem_unbounded h (fun v hv => Or.inl (hkeys v hv)) hrun bound
    ⟨y, h0, hcs, hbeat⟩

end Phases

/-! ## The fields of `Sound`, for `twoPhaseSimplex` -/

section Fields

variable {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
  {cs : List PolyConstraint} {result : SimplexResult}

/-- **A run that answers**, with what phase one says about its answer: either "infeasible",
or a feasible system that represents the transformed constraints, and the results of
optimising every objective pair over it. -/
theorem twoPhaseSimplex_eq_ok_cases (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
          result = { feasibleSystem := none, objectiveResults := [] }) ∨
        ∃ fs rs, fs.Represents reserved tCs ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result = { feasibleSystem := some fs, objectiveResults := rs }) := by
  obtain ⟨⟨tObjs, tCs, ts⟩, hpre⟩ :
      ∃ p, preprocess (collectAllVars objs cs) objs dm cs = p := ⟨_, rfl⟩
  obtain ⟨reserved, hres, hiff, -⟩ := exists_reserved_twoPhaseSimplex_iff hpre
  refine ⟨tObjs, tCs, ts, reserved, hpre, hres, ?_⟩
  rcases (hiff fuel result).mp h with hnone | ⟨fs, rs, hfs, hrs, hresult⟩
  · exact Or.inl hnone
  · exact Or.inr ⟨fs, rs, findFeasibleSolutionReserving_some hfs, hrs, hresult⟩

/-- **`Sound.infeasible`.** -/
theorem twoPhaseSimplex_infeasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hnone : result.feasibleSystem = none) (x : Assignment) : ¬ Feasible dm objs cs x := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨hfs, -⟩ | ⟨fs, rs, -, -, rfl⟩
  · exact not_feasible_of_preprocess hpre
      (not_feasibleNonneg_of_findFeasibleSolutionReserving_eq_none hfs tObjs) x
  · cases hnone

/-- **`Sound.feasible`.** -/
theorem twoPhaseSimplex_feasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) : ∃ x, Feasible dm objs cs x := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs, rs, hrep, -, -⟩
  · cases hsome
  · obtain ⟨y, hy⟩ := hrep.exists_feasibleNonneg tObjs
    exact ⟨_, feasible_decode hpre hy⟩

/-- **`Sound.objectives`.** -/
theorem twoPhaseSimplex_objectives (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) :
    result.objectiveResults.map (·.objectiveFunction) = objs := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs, rs, -, hrs, rfl⟩
  · cases hsome
  · rw [map_objectiveFunction_of_optimizeAllObjectives_eq_ok hrs]
    exact List.map_fst_zip (Nat.le_of_eq (length_of_preprocess hpre).symm)

/-- **One objective result**, traced back to its objective pair and the outcome of phase two
for it. -/
theorem exists_of_mem_objectiveResults (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) :
    ∃ tObjs tCs ts reserved fs tObj outcome,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      fs.Represents reserved tCs ∧
      (r.objectiveFunction, tObj) ∈ objs.zip tObjs ∧
      optimizeFeasibleSystem fuel tObj fs = .ok outcome ∧
      r.outcome = postprocess (collectAllVars objs cs) ts outcome := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs, rs, hrep, hrs, rfl⟩
  · cases hr
  · obtain ⟨⟨obj, tObj⟩, hpair, outcome, hout, rfl⟩ :=
      exists_of_mem_of_optimizeAllObjectives_eq_ok hrs hr
    exact ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, hres, hrep, hpair, hout, rfl⟩

/-- `Sound.optimal` and `Sound.keys` together: `postprocess_eq_optimal` gives both at once. -/
theorem twoPhaseSimplex_optimal_and_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) ∧
      ∀ var ∈ m, Mentions objs cs var := by
  obtain ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, hres, hrep, hpair, hout, hpost⟩ :=
    exists_of_mem_objectiveResults h hr
  rw [hm] at hpost
  cases outcome with
  | unbounded => cases hpost
  | optimal m₀ =>
    exact postprocess_eq_optimal hpre hpair
      (isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok hrep hres (List.of_mem_zip hpair).2 hout)
      hpost.symm

/-- **`Sound.optimal`.** -/
theorem twoPhaseSimplex_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) :=
  (twoPhaseSimplex_optimal_and_keys h hr hm).1

/-- **`Sound.keys`.** -/
theorem twoPhaseSimplex_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) : ∀ var ∈ m, Mentions objs cs var :=
  (twoPhaseSimplex_optimal_and_keys h hr hm).2

/-- **`Sound.unbounded`.** -/
theorem twoPhaseSimplex_unbounded (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) (hu : r.outcome = .unbounded) :
    IsUnbounded dm objs cs r.objectiveFunction := by
  obtain ⟨tObjs, tCs, ts, reserved, fs, tObj, outcome, hpre, hres, hrep, hpair, hout, hpost⟩ :=
    exists_of_mem_objectiveResults h hr
  rw [hu] at hpost
  cases outcome with
  | optimal m₀ => cases hpost
  | unbounded =>
    exact isUnbounded_of_preprocess hpre hpair
      (isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok hrep
        (hres tObj (List.of_mem_zip hpair).2) hout tObjs)

end Fields

/-! ## The theorem -/

/-- **The solver is sound.** With any amount of fuel, every answer of `solve` is true. -/
theorem solve_sound (fuel : Nat) : Sound (solve fuel) where
  infeasible := fun _ _ _ _ hs hnone =>
    twoPhaseSimplex_infeasible (solve_eq_some_iff.mp hs) hnone
  feasible := fun _ _ _ _ hs hsome => twoPhaseSimplex_feasible (solve_eq_some_iff.mp hs) hsome
  objectives := fun _ _ _ _ hs hsome => twoPhaseSimplex_objectives (solve_eq_some_iff.mp hs) hsome
  optimal := fun _ _ _ _ hs _ hr _ hm => twoPhaseSimplex_optimal (solve_eq_some_iff.mp hs) hr hm
  keys := fun _ _ _ _ hs _ hr _ hm => twoPhaseSimplex_keys (solve_eq_some_iff.mp hs) hr hm
  unbounded := fun _ _ _ _ hs _ hr hu => twoPhaseSimplex_unbounded (solve_eq_some_iff.mp hs) hr hu

end Linear.Simplex

/-! # No impossible state; termination, given that `simplexPivot` stops

Scratch for `Proofs/Termination.lean`. Scratch style. -/

namespace Linear.Simplex

open Std

/-- **The only error of the solver is running out of fuel.** No run, with any fuel, on any
problem, reaches a state the Haskell treats as impossible. Unlike `only_error_is_outOfFuel` of
`Proofs/Fuel.lean`, this does not assume that the solver terminates. -/
theorem twoPhaseSimplex_error {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {err : SolverError}
    (h : twoPhaseSimplex fuel dm objs cs = .error err) : err = .outOfFuel := by
  obtain ⟨⟨tObjs, tCs, ts⟩, hpre⟩ :
      ∃ p, preprocess (collectAllVars objs cs) objs dm cs = p := ⟨_, rfl⟩
  obtain ⟨reserved, hres, -, hiff⟩ := exists_reserved_twoPhaseSimplex_iff hpre
  rcases (hiff fuel err).mp h with hfs | ⟨fs, hfs, hrs⟩
  · exact findFeasibleSolutionReserving_error hfs
  · obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_optimizeAllObjectives_eq_error hrs
    exact optimizeFeasibleSystem_error (findFeasibleSolutionReserving_some hfs)
      (fun v hv => Or.inl (hres tObj (List.of_mem_zip hpair).2 v hv)) hone

/-- Finitely many runs that each answer with their own fuel answer with one common fuel, when
more fuel keeps an answer. -/
theorem exists_fuel_forall_mem {α : Type} {P : Nat → α → Prop}
    (hmono : ∀ {fuel fuel' : Nat} {a : α}, fuel ≤ fuel' → P fuel a → P fuel' a) (l : List α)
    (h : ∀ a ∈ l, ∃ fuel, P fuel a) : ∃ fuel, ∀ a ∈ l, P fuel a := by
  induction l with
  | nil => exact ⟨0, fun _ ha => nomatch ha⟩
  | cons a l ih =>
    obtain ⟨f₁, h₁⟩ := h a List.mem_cons_self
    obtain ⟨f₂, h₂⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max f₁ f₂, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono (Nat.le_max_left f₁ f₂) h₁
    · exact hmono (Nat.le_max_right f₁ f₂) (h₂ b hb)

/-- **Termination, reduced to one statement about `simplexPivot`.** If `simplexPivot` answers,
with some fuel, on every feasible dictionary that has its objective row, then the solver
answers every problem with some fuel. The hypothesis is what Bland's rule gives; it is not
proved in this development yet. -/
theorem terminates_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Terminates solve := by
  intro dm objs cs
  obtain ⟨⟨tObjs, tCs, ts⟩, hpre⟩ :
      ∃ p, preprocess (collectAllVars objs cs) objs dm cs = p := ⟨_, rfl⟩
  obtain ⟨reserved, hres, hiff, -⟩ := exists_reserved_twoPhaseSimplex_iff hpre
  obtain ⟨z, d, hf, hz, hok⟩ := exists_dict_findFeasibleSolutionReserving_ok reserved tCs
  obtain ⟨fuel₁, r, hr⟩ := hpivot z d hf hz
  obtain ⟨o, ho⟩ := hok fuel₁ ⟨r, hr⟩
  cases o with
  | none => exact ⟨fuel₁, _, solve_eq_some_iff.mpr ((hiff fuel₁ _).mpr (Or.inl ⟨ho, rfl⟩))⟩
  | some fs =>
    have hrep := findFeasibleSolutionReserving_some ho
    have hall : ∀ pair ∈ objs.zip tObjs,
        ∃ fuel, ∃ o, optimizeFeasibleSystem fuel pair.2 fs = .ok o := by
      rintro ⟨obj, tObj⟩ hpair
      obtain ⟨z, d, hf, hz, hok⟩ :=
        exists_dict_optimizeFeasibleSystem_ok hrep (fun v hv => Or.inl (hres tObj (List.of_mem_zip hpair).2 v hv))
      obtain ⟨fuel, r, hr⟩ := hpivot z d hf hz
      exact ⟨fuel, hok fuel ⟨r, hr⟩⟩
    obtain ⟨fuel₂, h₂⟩ := exists_fuel_forall_mem
      (P := fun fuel (pair : ObjectiveFunction × ObjectiveFunction) =>
        ∃ o, optimizeFeasibleSystem fuel pair.2 fs = .ok o)
      (fun hle ⟨o, ho⟩ => ⟨o, optimizeFeasibleSystem_eq_ok_of_le hle ho⟩) _ hall
    obtain ⟨rs, hrs⟩ := optimizeAllObjectives_eq_ok_of_forall (fuel := max fuel₁ fuel₂)
      (vars := collectAllVars objs cs) (ts := ts) fun pair hpair =>
        let ⟨o, ho⟩ := h₂ pair hpair
        ⟨o, optimizeFeasibleSystem_eq_ok_of_le (Nat.le_max_right fuel₁ fuel₂) ho⟩
    exact ⟨max fuel₁ fuel₂, _, solve_eq_some_iff.mpr ((hiff _ _).mpr (Or.inr ⟨fs, rs,
      findFeasibleSolutionReserving_eq_ok_of_le (Nat.le_max_left fuel₁ fuel₂) ho, hrs, rfl⟩))⟩

/-- **Total correctness, given that `simplexPivot` stops.** -/
theorem solve_correct_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Correct solve :=
  ⟨solve_sound, terminates_of_simplexPivot hpivot, solve_fuelMonotone⟩

end Linear.Simplex

/-! # The consumer the weaker hypothesis is for: phase one and phase two called one after the
other, with no reserved id, for an objective over the variables of the constraints. With the
plan's hypothesis (`v ∈ reserved`, here `v ∈ ∅`) these would hold for the empty objective
only. -/

namespace Linear.Simplex

open Std

example {fuel fuel' : Nat} {cs : List PolyConstraint} {fs : FeasibleSystem}
    {obj : ObjectiveFunction} (hobj : ∀ v, v ∈ obj.objective → ∃ c ∈ cs, v ∈ c.lhs)
    (h1 : findFeasibleSolution fuel cs = .ok (some fs)) {m : VarLitMap}
    (h2 : optimizeFeasibleSystem fuel' obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y :=
  optimizeFeasibleSystem_optimal (findFeasibleSolution_some h1) (fun v hv => Or.inr (hobj v hv)) h2

example {fuel fuel' : Nat} {cs : List PolyConstraint} {fs : FeasibleSystem}
    {obj : ObjectiveFunction} (hobj : ∀ v, v ∈ obj.objective → ∃ c ∈ cs, v ∈ c.lhs)
    (h1 : findFeasibleSolution fuel cs = .ok (some fs))
    (h2 : optimizeFeasibleSystem fuel' obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound :=
  optimizeFeasibleSystem_unbounded (findFeasibleSolution_some h1)
    (fun v hv => Or.inr (hobj v hv)) h2 bound

end Linear.Simplex


/-! # ===== The planner's scratch/Bland.lean, unchanged apart from its import line ===== -/


/-!
# Scratch: `simplexPivot` terminates (Bland's rule)

Kernel-checked scratch for branch `proof/bland`: the whole proof of

```
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r
```

with no `sorry` and the standard axioms only (see the end of the file). It
imports `Proofs/SimplexPivot.lean` only. Scratch style: one file, the general
lemmas at the top where the library would put them in `LinearExpr.lean` and
`MapLemmas.lean`. `plan.md` says where each part goes. The parts:

0. General additions: the selection `minKey?` of a `filter` picks the least
   key; signs of a product on `Rat`; a positive value has a positive term.
1. The direction of a ray, and Bland's identity between the rows of one
   variable in two dictionaries.
2. `PivotStep`: one pivoting iteration of the loop, and what it gives.
3. `IsRun`: consecutive iterations, and the invariants along a run.
4. Bland's argument: the bases of a run are pairwise distinct.
5. Counting: the bases of a run are subsets of a fixed finite set.
6. `simplexPivot_terminates`.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## 0. General additions -/

section Least

/-- The selection picks the least key that passes the test: a key whose entry
passes is not below the selected one. With the test `c > 0` this is the
entering half of Bland's rule. -/
theorem le_of_minKey?_filter_eq_some (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (k : Var) (h : (expr.filter p).minKey? = some k) (v : Var) (c : SimplexNum)
    (hc : expr[v]? = some c) (hp : p v c = true) : k ≤ v := by
  have hv : v ∈ expr.filter p := by
    rw [TreeMap.mem_iff_isSome_getElem?, TreeMap.getElem?_filter', hc]
    simp only [Option.filter, hp, ↓reduceIte, Option.isSome_some]
  exact Nat.isLE_compare.mp ((TreeMap.minKey?_eq_some_iff_mem_and_forall.mp h).2 v hv)

/-- **The entering variable is the least improving one.** A variable with a
positive coefficient in the objective row is not below the selected one. -/
theorem le_of_coeff_pos_of_minKey?_filter_eq_some {expr : VarLitMapSum} {e : Var}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = some e) {v : Var} (hv : 0 < coeff expr v) :
    e ≤ v :=
  le_of_minKey?_filter_eq_some expr _ e h v _
    (getElem?_eq_some_coeff_of_coeff_ne_zero (Rat.ne_of_gt hv)) (decide_eq_true hv)

end Least

section Signs

/-- A product of a positive and a negative number is not positive. -/
theorem not_mul_pos_of_pos_of_neg {a b : SimplexNum} (ha : 0 < a) (hb : b < 0) :
    ¬ 0 < a * b := by
  have h := Rat.mul_pos ha (by grind : (0 : SimplexNum) < -b)
  rw [Rat.mul_neg] at h
  grind

/-- If a product is positive and its first factor is not, both factors are
negative. -/
theorem neg_of_mul_pos_of_nonpos {a b : SimplexNum} (h : 0 < a * b) (ha : a ≤ 0) :
    a < 0 ∧ b < 0 := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Rat.zero_mul] at h
    exact Rat.lt_irrefl h
  have hneg : a < 0 := by grind
  refine ⟨hneg, Rat.not_le.mp fun hb => ?_⟩
  have h' := Rat.mul_nonneg (by grind : (0 : SimplexNum) ≤ -a) hb
  rw [Rat.neg_mul] at h'
  grind

/-- An expression with a positive value has a positive term. The
contrapositive of `evalLinear_nonpos`. -/
theorem exists_mul_pos_of_evalLinear_pos (expr : VarLitMapSum) (x : Assignment)
    (h : 0 < evalLinear expr x) : ∃ v, 0 < coeff expr v * x v :=
  Classical.byContradiction fun hno =>
    Rat.not_le.mpr h (evalLinear_nonpos expr x fun v =>
      Rat.not_lt.mp fun hv => hno ⟨v, hv⟩)

end Signs

/-! ## 1. The direction of a ray, and Bland's identity

The ray of a variable `e` in a dictionary `d` is the set of points
`d.extend (fun w => if w = e then t else 0)`. It is a line: the basic solution
plus `t` times a direction that does not depend on `t`. -/

section Direction

/-- The direction of the ray of `e` in `d`: how fast each variable moves when
the non-basic variable `e` grows and the other non-basic variables stay 0. A
basic variable moves by its row's coefficient of `e`; `e` itself moves by 1; no
other variable moves. -/
def Dict.direction (dict : Dict) (e : Var) : Assignment :=
  fun var => match dict[var]? with
    | some row => coeff row.varMapSum e
    | none => if var = e then 1 else 0

/-- The direction at a basic variable: its row's coefficient of `e`. -/
theorem Dict.direction_of_getElem?_eq_some (d : Dict) (e : Var) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.direction e v = coeff row.varMapSum e := by
  simp only [Dict.direction, h]

/-- The direction at a variable that is not basic: 1 at `e`, 0 elsewhere. -/
theorem Dict.direction_of_not_mem (d : Dict) (e : Var) {v : Var} (hv : v ∉ d) :
    d.direction e v = if v = e then 1 else 0 := by
  simp only [Dict.direction, TreeMap.getElem?_eq_none hv]

/-- The points of the ray of `e`: the basic solution plus `t` times the
direction. -/
theorem Dict.extend_single_eq_add_mul (d : Dict) (e : Var) (t : SimplexNum) :
    d.extend (fun w => if w = e then t else 0)
      = fun v => d.extend (fun _ => 0) v + t * d.direction e v := by
  funext v
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv, d.extend_of_getElem?_eq_none _ hv,
      d.direction_of_not_mem e (not_mem_of_getElem?_eq_none hv)]
    by_cases hve : v = e
    · simp only [hve, ↓reduceIte]
      grind
    · simp only [hve, ↓reduceIte]
      grind
  | some row =>
    rw [d.extend_single_of_getElem?_eq_some e t hv, d.extend_zero_of_getElem?_eq_some hv,
      d.direction_of_getElem?_eq_some e hv]
    grind

/-- **Bland's identity.** Let `z` be basic in two dictionaries, with rows `r₁`
in `d₁` and `r₂` in `d₂`, and let every solution of `d₁` solve `d₂`. Then the
coefficient of `e` in `r₁` is the value of the expression of `r₂` at the
direction of the ray of `e` in `d₁`. In the usual notation, with `B` the basis
of `d₁`: `c_e = c*_e + Σ_{i ∈ B} c*_i a_ie` (the first term only when `e` is
not basic in `d₁`).

The two points compared, the basic solution of `d₁` and the point of the ray at
`t = 1`, are solutions of `d₁` and need not be non-negative. -/
theorem Dict.coeff_eq_evalLinear_direction {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (e : Var) :
    coeff r₁.varMapSum e = evalLinear r₂.varMapSum (d₁.direction e) := by
  have h0 := hsat _ (Dict.sat_extend h₁ (fun _ => 0)) z r₂ hr₂
  have h1 := hsat _ (Dict.sat_extend h₁ (fun w => if w = e then 1 else 0)) z r₂ hr₂
  rw [d₁.extend_single_eq_add_mul e 1, DictValue.value_add_mul, ← h0] at h1
  dsimp only at h1
  rw [d₁.extend_zero_of_getElem?_eq_some hr₁, d₁.direction_of_getElem?_eq_some e hr₁] at h1
  grind

/-- **Bland's identity, as the sign fact the termination proof uses.** If the
coefficient of `e` in the row of `z` in `d₁` is positive, then some variable
`v` has a coefficient in the row of `z` in `d₂` whose product with the
direction of the ray of `e` in `d₁` at `v` is positive. -/
theorem Dict.exists_mul_direction_pos {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z e : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (hpos : 0 < coeff r₁.varMapSum e) :
    ∃ v, 0 < coeff r₂.varMapSum v * d₁.direction e v := by
  rw [Dict.coeff_eq_evalLinear_direction h₁ hsat hr₁ hr₂ e] at hpos
  exact exists_mul_pos_of_evalLinear_pos _ _ hpos

end Direction

/-! ## 2. One pivoting iteration of the loop

`PivotStep z d e l d'` says that the loop of `simplexPivot`, on the dictionary
`d`, pivots: it selects `e` to enter and `l` to leave, and goes on with `d'`.
The lemmas of this section are everything the termination proof reads off one
iteration; after them no proof mentions `simplexPivot.ratioTest`, `minKey?` or
`pivot`. -/

section PivotStep

/-- One iteration of the loop of `simplexPivot` that pivots: on the dictionary
`d` the solver selects `e` to enter and `l` to leave, the pivot succeeds, and
the loop goes on with `d'`. -/
def PivotStep (z : Var) (d : Dict) (e l : Var) (d' : Dict) : Prop :=
  ∃ rowz, d[z]? = some rowz ∧ (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e ∧
    simplexPivot.ratioTest z d e = some l ∧ pivot l e d = .ok d'

variable {z e l : Var} {d d' : Dict}

/-- **The entering variable (Bland's rule, first half).** It has a positive
coefficient in the objective row, and no variable below it has one. -/
theorem PivotStep.entering (h : PivotStep z d e l d') :
    ∃ rowz, d[z]? = some rowz ∧ 0 < coeff rowz.varMapSum e ∧
      ∀ v, 0 < coeff rowz.varMapSum v → e ≤ v := by
  obtain ⟨rowz, hz, he, -, -⟩ := h
  exact ⟨rowz, hz, coeff_pos_of_minKey?_filter_eq_some he,
    fun v hv => le_of_coeff_pos_of_minKey?_filter_eq_some he hv⟩

/-- **The leaving variable (Bland's rule, second half).** This is
`ratioTest_eq_some`: the row of `l` limits `e`, its ratio is the least, and
among the rows of least ratio `l` is the least variable. -/
theorem PivotStep.leaving (h : PivotStep z d e l d') :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v) := by
  obtain ⟨-, -, -, hl, -⟩ := h
  exact ratioTest_eq_some hl

/-- The basis after the iteration: the entering variable comes in and the
leaving variable goes out. -/
theorem PivotStep.mem_iff (h : PivotStep z d e l d') (v : Var) :
    v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l) := by
  obtain ⟨-, -, -, -, hpiv⟩ := h
  exact mem_of_pivot_eq_ok hpiv v

/-- The leaving variable is basic. -/
theorem PivotStep.leaving_mem (h : PivotStep z d e l d') : l ∈ d := by
  obtain ⟨-, row, hrow, -⟩ := h.leaving
  exact mem_of_getElem?_eq_some hrow

/-- The entering variable is not basic, in a well-formed dictionary: it has a
nonzero coefficient in the objective row. -/
theorem PivotStep.entering_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : e ∉ d := by
  obtain ⟨rowz, hz, hpos, -⟩ := h.entering
  exact hwf.not_mem_of_coeff_ne_zero hz (Rat.ne_of_gt hpos)

/-- The entering variable is basic after the iteration. -/
theorem PivotStep.entering_mem (h : PivotStep z d e l d') : e ∈ d' :=
  (h.mem_iff e).mpr (Or.inl rfl)

/-- The leaving variable is not basic after the iteration, in a well-formed
dictionary. -/
theorem PivotStep.leaving_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : l ∉ d' := by
  intro hl
  rcases (h.mem_iff l).mp hl with hle | ⟨-, hne⟩
  · exact h.entering_not_mem hwf (hle ▸ h.leaving_mem)
  · exact hne rfl

/-- The iteration keeps the dictionary feasible. -/
theorem PivotStep.feasible (hf : d.Feasible z) (h : PivotStep z d e l d') : d'.Feasible z := by
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨d'', hpiv', hf', -⟩ := simplexPivot_step hf hz he hl
  rw [hpiv] at hpiv'
  cases hpiv'
  exact hf'

/-- The iteration keeps the solutions, feasible or not. -/
theorem PivotStep.sat_iff (hf : d.Feasible z) (h : PivotStep z d e l d') (x : Assignment) :
    d'.Sat x ↔ d.Sat x := by
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨d'', hpiv', -, hsat, -⟩ := simplexPivot_step hf hz he hl
  rw [hpiv] at hpiv'
  cases hpiv'
  exact hsat x

/-- **The constants of one iteration.** The new row of the entering variable
has a non-negative constant, the length of the step; the objective row is
still there, and its constant grew by the step times the (positive)
coefficient of the entering variable. -/
theorem PivotStep.constants (hf : d.Feasible z) (h : PivotStep z d e l d') :
    ∃ rowz rowz' rowe', d[z]? = some rowz ∧ d'[z]? = some rowz' ∧ d'[e]? = some rowe' ∧
      0 < coeff rowz.varMapSum e ∧ 0 ≤ rowe'.constant ∧
      rowz'.constant = rowz.constant + coeff rowz.varMapSum e * rowe'.constant := by
  have hed := h.entering_not_mem hf.wellFormed
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨hlz, row, hrow, hcneg, hconst, -⟩ := ratioTest_eq_some hl
  have hc := getElem?_eq_some_coeff_of_coeff_ne_zero (Rat.ne_of_lt hcneg)
  have hze : z ≠ e := fun heq => hed (heq ▸ mem_of_getElem?_eq_some hz)
  obtain ⟨rowz', hz', hconst'⟩ := pivot_constant hrow hc hpiv hz hze (Ne.symm hlz)
  refine ⟨rowz, rowz', pivot.pivotEnteringRow l e row (coeff row.varMapSum e), hz, hz', ?_,
    coeff_pos_of_minKey?_filter_eq_some he, ?_, ?_⟩
  · rw [getElem?_of_pivot_eq_ok hrow hc hpiv, ite_eq_left rfl]
  · rw [pivotEnteringRow_constant]
    exact div_nonneg_of_pos hconst (by grind)
  · rw [hconst', pivotEnteringRow_constant]

/-- The objective value of the basic solution does not decrease. -/
theorem PivotStep.objective_le (hf : d.Feasible z) (h : PivotStep z d e l d') :
    d.extend (fun _ => 0) z ≤ d'.extend (fun _ => 0) z := by
  obtain ⟨rowz, rowz', rowe', hz, hz', -, hpos, hstep, hconst⟩ := h.constants hf
  rw [d.extend_zero_of_getElem?_eq_some hz, d'.extend_zero_of_getElem?_eq_some hz', hconst]
  have hgain := Rat.mul_nonneg (Rat.le_of_lt hpos) hstep
  grind

/-- **A degenerate iteration does not move the basic solution.** If the
objective value of the basic solution did not change, the step had length 0,
so the basic solution is the same point. -/
theorem PivotStep.extend_zero_eq (hf : d.Feasible z) (h : PivotStep z d e l d')
    (hobj : d'.extend (fun _ => 0) z = d.extend (fun _ => 0) z) :
    d'.extend (fun _ => 0) = d.extend (fun _ => 0) := by
  obtain ⟨rowz, rowz', rowe', hz, hz', he', hpos, -, hconst⟩ := h.constants hf
  rw [d.extend_zero_of_getElem?_eq_some hz, d'.extend_zero_of_getElem?_eq_some hz', hconst] at hobj
  have hstep : rowe'.constant = 0 := by grind
  refine Dict.eq_of_sat_of_agree hf.wellFormed
    ((h.sat_iff hf _).mp (Dict.sat_extend (h.feasible hf).wellFormed _))
    (Dict.sat_extend hf.wellFormed _) fun v hv => ?_
  rw [d.extend_zero_of_not_mem hv]
  by_cases hve : v = e
  · rw [hve, d'.extend_zero_of_getElem?_eq_some he', hstep]
  · exact d'.extend_zero_of_not_mem fun hv' =>
      ((h.mem_iff v).mp hv').elim hve fun hvd => hv hvd.1

end PivotStep

/-! ## 3. Runs

A run is `n` consecutive pivoting iterations of the loop. It is given by the
dictionaries it visits, `D 0, …, D n`, and the variables `E k` and `L k` that
enter and leave at `D k`. Positions are numbers, so "the largest variable that
enters" and "the iteration where it leaves" can be named directly. -/

section Run

/-- `n` consecutive pivoting iterations of the loop of `simplexPivot`: it
visits `D 0, …, D n`, and at `D k` the variable `E k` enters and `L k`
leaves. Nothing is said about `D`, `E`, `L` beyond position `n`. -/
def IsRun (z : Var) (n : Nat) (D : Nat → Dict) (E L : Nat → Var) : Prop :=
  ∀ k, k < n → PivotStep z (D k) (E k) (L k) (D (k + 1))

variable {z : Var} {n : Nat} {D : Nat → Dict} {E L : Nat → Var}

/-- Every dictionary of a run from a feasible dictionary is feasible. -/
theorem IsRun.feasible (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {k : Nat} (hk : k ≤ n) :
    (D k).Feasible z := by
  induction k with
  | zero => exact hf
  | succ k ih => exact (hrun k (Nat.lt_of_succ_le hk)).feasible (ih (Nat.le_of_succ_le hk))

/-- Every dictionary of a run has the solutions of the first, feasible or
not. -/
theorem IsRun.sat_iff (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {k : Nat} (hk : k ≤ n)
    (x : Assignment) : (D k).Sat x ↔ (D 0).Sat x := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    exact ((hrun k (Nat.lt_of_succ_le hk)).sat_iff (hrun.feasible hf hk') x).trans (ih hk')

/-- The objective value of the basic solution does not decrease along a
run. -/
theorem IsRun.objective_le (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ n) :
    (D a).extend (fun _ => 0) z ≤ (D b).extend (fun _ => 0) z := by
  induction b with
  | zero =>
    rw [Nat.le_zero.mp hab]
    exact Rat.le_refl
  | succ b ih =>
    by_cases hlast : a = b + 1
    · rw [hlast]
      exact Rat.le_refl
    · exact Rat.le_trans (ih (by omega) (Nat.le_of_succ_le hb))
        ((hrun b (Nat.lt_of_succ_le hb)).objective_le (hrun.feasible hf (Nat.le_of_succ_le hb)))

/-- A basic variable stays basic for as long as it does not leave. -/
theorem IsRun.mem_of_mem (hrun : IsRun z n D E L) {v : Var} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ n) (hstay : ∀ k, a ≤ k → k < b → L k ≠ v) (hv : v ∈ D a) : v ∈ D b := by
  induction b with
  | zero =>
    rw [← Nat.le_zero.mp hab]
    exact hv
  | succ b ih =>
    by_cases hlast : a = b + 1
    · rw [← hlast]
      exact hv
    · have hab' : a ≤ b := by omega
      exact ((hrun b (Nat.lt_of_succ_le hb)).mem_iff v).mpr (Or.inr
        ⟨ih hab' (Nat.le_of_succ_le hb) (fun k hak hkb => hstay k hak (Nat.lt_succ_of_lt hkb)),
          Ne.symm (hstay b hab' (Nat.lt_succ_self b))⟩)

/-- A variable that is not basic stays so for as long as it does not enter. -/
theorem IsRun.not_mem_of_not_mem (hrun : IsRun z n D E L) {v : Var} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ n) (hstay : ∀ k, a ≤ k → k < b → E k ≠ v) (hv : v ∉ D a) : v ∉ D b := by
  induction b with
  | zero =>
    rw [← Nat.le_zero.mp hab]
    exact hv
  | succ b ih =>
    by_cases hlast : a = b + 1
    · rw [← hlast]
      exact hv
    · have hab' : a ≤ b := by omega
      intro hmem
      rcases ((hrun b (Nat.lt_of_succ_le hb)).mem_iff v).mp hmem with hve | ⟨hvb, -⟩
      · exact hstay b hab' (Nat.lt_succ_self b) hve.symm
      · exact ih hab' (Nat.le_of_succ_le hb)
          (fun k hak hkb => hstay k hak (Nat.lt_succ_of_lt hkb)) hvb

/-- A part of a run is a run: the `m` iterations from position `i` on. -/
theorem IsRun.shift (hrun : IsRun z n D E L) {i m : Nat} (h : i + m ≤ n) :
    IsRun z m (fun k => D (i + k)) (fun k => E (i + k)) (fun k => L (i + k)) :=
  fun k hk => hrun (i + k) (by omega)

/-- Among finitely many values of a sequence of numbers there is a largest. -/
theorem exists_max_lt (f : Nat → Nat) {n : Nat} (hn : 0 < n) :
    ∃ q, q < n ∧ ∀ k, k < n → f k ≤ f q := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    by_cases h0 : n = 0
    · refine ⟨0, Nat.succ_pos n, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      rw [hk0]
      exact Nat.le_refl _
    · obtain ⟨q, hq, hmax⟩ := ih (Nat.pos_of_ne_zero h0)
      by_cases hle : f n ≤ f q
      · refine ⟨q, Nat.lt_succ_of_lt hq, fun k hk => ?_⟩
        by_cases hkn : k = n
        · rw [hkn]
          exact hle
        · exact hmax k (by omega)
      · refine ⟨n, Nat.lt_succ_self n, fun k hk => ?_⟩
        by_cases hkn : k = n
        · rw [hkn]
          exact Nat.le_refl _
        · have := hmax k (by omega)
          omega

end Run

/-! ## 4. Bland's argument: no basis occurs twice in a run

Suppose a run from a feasible dictionary comes back to its first basis. The
first and the last dictionary then have the same basic solution, so the
objective value did not change, so no iteration moved the basic solution.
Let `t` be the largest variable that enters during the run; it also leaves.
Compare the dictionary `D p` where `t` leaves (and `s` enters) with the
dictionary `D q` where `t` enters, by Bland's identity. This gives a variable
`r < t` whose row in `D p` limits `s` and has constant 0, so the ratio test
at `D p` would have preferred `r` to `t`. -/

section NoRepeat

variable {z : Var} {n : Nat} {D : Nat → Dict} {E L : Nat → Var}

/-- **A run does not come back to its first basis.** -/
theorem IsRun.basis_ne (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) (hn : 0 < n) :
    ¬ ∀ v, v ∈ D 0 ↔ v ∈ D n := by
  intro hsame
  have hfk : ∀ k, k ≤ n → (D k).Feasible z := fun k hk => hrun.feasible hf hk
  have hsatk : ∀ k, k ≤ n → ∀ x, (D k).Sat x ↔ (D 0).Sat x := fun k hk => hrun.sat_iff hf hk
  -- the first and the last dictionary have the same basic solution
  have hends : (D 0).extend (fun _ => 0) = (D n).extend (fun _ => 0) :=
    Dict.extend_eq_of_sat_iff hf.wellFormed (hfk n (Nat.le_refl n)).wellFormed hsame
      (fun x => (hsatk n (Nat.le_refl n) x).symm) _
  -- so the objective value is the same at every position
  have hobj : ∀ k, k ≤ n → (D k).extend (fun _ => 0) z = (D 0).extend (fun _ => 0) z := by
    intro k hk
    have hlow := hrun.objective_le hf (Nat.zero_le k) hk
    have hhigh := hrun.objective_le hf hk (Nat.le_refl n)
    rw [← hends] at hhigh
    exact Rat.le_antisymm hhigh hlow
  -- so every iteration is degenerate, and the basic solution never moves
  have hbasic : ∀ k, k ≤ n → (D k).extend (fun _ => 0) = (D 0).extend (fun _ => 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      rw [← ih hk']
      exact (hrun k (Nat.lt_of_succ_le hk)).extend_zero_eq (hfk k hk')
        (by rw [hobj (k + 1) hk, hobj k hk'])
  -- `t = E q` is the largest variable that enters
  obtain ⟨q, hq, hmax⟩ := exists_max_lt E hn
  have hfq := hfk q (Nat.le_of_lt hq)
  have htq : E q ∉ D q := (hrun q hq).entering_not_mem hfq.wellFormed
  -- `t` also leaves, at some position `p`: otherwise it would be basic from
  -- `q + 1` to the end, hence at the start, hence at `q`
  obtain ⟨p, hp, hLp⟩ : ∃ p, p < n ∧ L p = E q := by
    apply Classical.byContradiction
    intro hno
    have hstay : ∀ k, k < n → L k ≠ E q := fun k hk hL => hno ⟨k, hk, hL⟩
    have hend : E q ∈ D n :=
      hrun.mem_of_mem (Nat.succ_le_of_lt hq) (Nat.le_refl n) (fun k _ hk => hstay k hk)
        (hrun q hq).entering_mem
    exact htq (hrun.mem_of_mem (Nat.zero_le q) (Nat.le_of_lt hq)
      (fun k _ hk => hstay k (Nat.lt_trans hk hq)) ((hsame _).mpr hend))
  have hfp := hfk p (Nat.le_of_lt hp)
  -- at `D p`: `s = E p` enters and `t` leaves
  obtain ⟨rowzp, hzp, hcs, -⟩ := (hrun p hp).entering
  obtain ⟨-, rowt, hrowt, hats, -, hmin⟩ := (hrun p hp).leaving
  -- at `D q`: `t` enters, and is the least improving variable
  obtain ⟨rowzq, hzq, hct, hleast⟩ := (hrun q hq).entering
  -- `s < t`
  have hst : E p < E q :=
    Nat.lt_of_le_of_ne (hmax p hp) fun heq =>
      (hrun p hp).entering_not_mem hfp.wellFormed (heq ▸ hLp ▸ (hrun p hp).leaving_mem)
  -- so `s` is not improving in `D q`
  have hcs' : coeff rowzq.varMapSum (E p) ≤ 0 :=
    Rat.not_lt.mp fun hpos => Nat.not_le_of_lt hst (hleast _ hpos)
  -- Bland's identity between the objective rows of `D p` and `D q`
  obtain ⟨r, hr⟩ := Dict.exists_mul_direction_pos hfp.wellFormed
    (fun x hx => (hsatk q (Nat.le_of_lt hq) x).mpr ((hsatk p (Nat.le_of_lt hp) x).mp hx))
    hzp hzq hcs
  cases hrp : (D p)[r]? with
  | none =>
    -- `r` is not basic in `D p`: its direction is 1 at `s` and 0 elsewhere
    rw [(D p).direction_of_not_mem _ (not_mem_of_getElem?_eq_none hrp)] at hr
    by_cases hrs : r = E p
    · rw [ite_eq_left hrs, Rat.mul_one, hrs] at hr
      exact Rat.not_lt.mpr hcs' hr
    · rw [ite_eq_right hrs, Rat.mul_zero] at hr
      exact Rat.lt_irrefl hr
  | some rowr =>
    -- `r` is basic in `D p`, and `c*_r * a_rs > 0`
    rw [(D p).direction_of_getElem?_eq_some _ hrp] at hr
    have hcr0 : coeff rowzq.varMapSum r ≠ 0 := by
      intro h0
      rw [h0, Rat.zero_mul] at hr
      exact Rat.lt_irrefl hr
    -- `r` is not basic in `D q`, so it is not `z`
    have hrq : r ∉ D q := hfq.wellFormed.not_mem_of_coeff_ne_zero hzq hcr0
    have hrz : r ≠ z := fun h => hrq (h ▸ mem_of_getElem?_eq_some hzq)
    -- `r` enters somewhere: otherwise it would be non-basic from `q` to the
    -- end, hence at the start, hence at `p`
    obtain ⟨k, hk, hEk⟩ : ∃ k, k < n ∧ E k = r := by
      apply Classical.byContradiction
      intro hno
      have hstay : ∀ k, k < n → E k ≠ r := fun k hk hE => hno ⟨k, hk, hE⟩
      have hend : r ∉ D n :=
        hrun.not_mem_of_not_mem (Nat.le_of_lt hq) (Nat.le_refl n) (fun k _ hk => hstay k hk) hrq
      exact hrun.not_mem_of_not_mem (Nat.zero_le p) (Nat.le_of_lt hp)
        (fun k _ hk => hstay k (Nat.lt_trans hk hp)) (fun h => hend ((hsame _).mp h))
        (mem_of_getElem?_eq_some hrp)
    have hrle : r ≤ E q := hEk ▸ hmax k hk
    -- `r ≠ t`: at `t` the product is negative
    have hrne : r ≠ E q := by
      intro heq
      rw [heq, ← hLp, hrowt] at hrp
      cases hrp
      rw [heq] at hr
      exact not_mul_pos_of_pos_of_neg hct hats hr
    -- so `r < t`, `r` is not improving in `D q`, and its row in `D p` limits `s`
    have hrlt : r < E q := Nat.lt_of_le_of_ne hrle hrne
    have hcr : coeff rowzq.varMapSum r ≤ 0 :=
      Rat.not_lt.mp fun hpos => Nat.not_le_of_lt hrlt (hleast _ hpos)
    obtain ⟨-, hars⟩ := neg_of_mul_pos_of_nonpos hr hcr
    -- the rows of `r` and of `t` in `D p` have constant 0: both variables are
    -- 0 in the basic solution, `r` because it is not basic in `D q` and `t`
    -- because it is not basic in `D (p + 1)`
    have hbr : rowr.constant = 0 := by
      rw [← (D p).extend_zero_of_getElem?_eq_some hrp, hbasic p (Nat.le_of_lt hp),
        ← hbasic q (Nat.le_of_lt hq)]
      exact (D q).extend_zero_of_not_mem hrq
    have hbt : rowt.constant = 0 := by
      rw [← (D p).extend_zero_of_getElem?_eq_some hrowt, hbasic p (Nat.le_of_lt hp),
        ← hbasic (p + 1) (Nat.succ_le_of_lt hp)]
      exact (D (p + 1)).extend_zero_of_not_mem ((hrun p hp).leaving_not_mem hfp.wellFormed)
    -- the ratios tie at 0, so the ratio test took the smaller variable
    have hLr : L p ≤ r :=
      (hmin r rowr hrz hrp hars (by rw [hbr]; exact Rat.le_refl)).2
        (by rw [hbr, hbt, Rat.div_def, Rat.div_def, Rat.zero_mul, Rat.zero_mul])
    exact Nat.not_le_of_lt hrlt (hLp ▸ hLr)

/-- **No basis occurs twice in a run** from a feasible dictionary. -/
theorem IsRun.basis_ne_of_lt (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {i j : Nat}
    (hij : i < j) (hj : j ≤ n) : ¬ ∀ v, v ∈ D i ↔ v ∈ D j := by
  intro hsame
  refine (hrun.shift (i := i) (m := j - i) (by omega)).basis_ne
    (hrun.feasible hf (by omega)) (by omega) fun v => ?_
  show v ∈ D (i + 0) ↔ v ∈ D (i + (j - i))
  rw [Nat.add_zero, (by omega : i + (j - i) = j)]
  exact hsame v

end NoRepeat

/-! ## 5. Counting: the bases of a run are subsets of a fixed finite set

A pivot introduces no variable, so every basic variable of a run is below a
number `N` that bounds the variables of the first dictionary. A set of
variables below `N` is a number below `2 ^ N`, and a list of distinct numbers
below `2 ^ N` has at most `2 ^ N` elements. -/

section Counting

/-- Every basic variable of the dictionary, and every key of every row, is
below `N`. -/
def Dict.VarsBelow (N : Nat) (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    var < N ∧ ∀ w, w ∈ row.varMapSum → w < N

/-- A bound for a list of rows. Auxiliary, for `Dict.exists_varsBelow`. -/
theorem exists_bound_of_list (rows : List (Var × DictValue)) :
    ∃ N, ∀ p, p ∈ rows → p.1 < N ∧ keyBound p.2.varMapSum ≤ N := by
  induction rows with
  | nil => exact ⟨0, fun p hp => by cases hp⟩
  | cons a rows ih =>
    obtain ⟨N, hN⟩ := ih
    have hle : N ≤ N + (a.1 + 1) + keyBound a.2.varMapSum :=
      Nat.le_trans (Nat.le_add_right N _) (Nat.le_add_right _ _)
    refine ⟨N + (a.1 + 1) + keyBound a.2.varMapSum, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self p.1)
        (Nat.le_trans (Nat.le_add_left _ N) (Nat.le_add_right _ _)), Nat.le_add_left _ _⟩
    · exact ⟨Nat.lt_of_lt_of_le (hN p hp).1 hle, Nat.le_trans (hN p hp).2 hle⟩

/-- Every dictionary has such a bound: it has finitely many rows, each with
finitely many keys. -/
theorem Dict.exists_varsBelow (d : Dict) : ∃ N, d.VarsBelow N := by
  obtain ⟨N, hN⟩ := exists_bound_of_list d.toList
  refine ⟨N, fun v row hv => ?_⟩
  have h := hN (v, row) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)
  exact ⟨h.1, fun w hw => Nat.lt_of_lt_of_le (lt_keyBound row.varMapSum w hw) h.2⟩

/-- A basic variable is below the bound. -/
theorem Dict.VarsBelow.lt_of_mem {N : Nat} {d : Dict} (hN : d.VarsBelow N) {v : Var}
    (hv : v ∈ d) : v < N :=
  (hN v _ (TreeMap.getElem?_eq_some_getElem hv)).1

/-- **A pivot introduces no variable.** With no hypothesis on the pivot. -/
theorem pivot_varsBelow {l e : Var} {d d' : Dict} {N : Nat} (hN : d.VarsBelow N)
    (h : pivot l e d = .ok d') : d'.VarsBelow N := by
  obtain ⟨row, c, hrow, hc, rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  have hl := hN l row hrow
  have hp : ∀ w, w ∈ (pivot.pivotEnteringRow l e row c).varMapSum → w < N := by
    intro w hw
    rcases (mem_pivotEnteringRow l e row c w).mp hw with hwl | ⟨hw', -⟩
    · rw [hwl]
      exact hl.1
    · exact hl.2 w hw'
  intro v r hv
  rcases (getElem?_updatedRows_eq_some_iff l e d _ v r).mp hv with
    ⟨hve, hr⟩ | ⟨-, -, r₀, hr₀, hr⟩
  · rw [hve, hr]
    exact ⟨hl.2 e (mem_of_getElem?_eq_some hc), hp⟩
  · refine ⟨(hN v r₀ hr₀).1, fun w hw => ?_⟩
    rw [hr] at hw
    rcases mem_substitute hw with hw' | ⟨hw', -⟩
    · exact hp w hw'
    · exact (hN v r₀ hr₀).2 w hw'

/-- Every dictionary of a run keeps the bound of the first. -/
theorem IsRun.varsBelow {z : Var} {n N : Nat} {D : Nat → Dict} {E L : Nat → Var}
    (hrun : IsRun z n D E L) (hN : (D 0).VarsBelow N) {k : Nat} (hk : k ≤ n) :
    (D k).VarsBelow N := by
  induction k with
  | zero => exact hN
  | succ k ih =>
    obtain ⟨-, -, -, -, hpiv⟩ := hrun k (Nat.lt_of_succ_le hk)
    exact pivot_varsBelow (ih (Nat.le_of_succ_le hk)) hpiv

/-- The basic variables below `n`, as a number: bit `v` is set when `v` is
basic. -/
def basisCode (d : Dict) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * basisCode d n + if n ∈ d then 1 else 0

/-- The code of the basic variables below `n` is below `2 ^ n`. -/
theorem basisCode_lt (d : Dict) (n : Nat) : basisCode d n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [basisCode, Nat.pow_succ]
    split <;> omega

/-- Dictionaries with the same code have the same basic variables below
`n`. -/
theorem mem_iff_of_basisCode_eq {d d' : Dict} {n : Nat} (h : basisCode d n = basisCode d' n)
    {v : Var} (hv : v < n) : v ∈ d ↔ v ∈ d' := by
  induction n with
  | zero => exact absurd hv (Nat.not_lt_zero v)
  | succ n ih =>
    rw [basisCode, basisCode] at h
    have hsplit : basisCode d n = basisCode d' n ∧ (n ∈ d ↔ n ∈ d') := by
      by_cases hd : n ∈ d
      · by_cases hd' : n ∈ d'
        · rw [ite_eq_left hd, ite_eq_left hd'] at h
          exact ⟨by omega, iff_of_true hd hd'⟩
        · rw [ite_eq_left hd, ite_eq_right hd'] at h
          exact absurd h (by omega)
      · by_cases hd' : n ∈ d'
        · rw [ite_eq_right hd, ite_eq_left hd'] at h
          exact absurd h (by omega)
        · rw [ite_eq_right hd, ite_eq_right hd'] at h
          exact ⟨by omega, iff_of_false hd hd'⟩
    by_cases hvn : v = n
    · rw [hvn]
      exact hsplit.2
    · exact ih hsplit.1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hv) hvn)

/-- **Pigeonhole.** There are no `M + 1` distinct numbers below `M`. -/
theorem not_injective_of_lt {M : Nat} (f : Nat → Nat) (hlt : ∀ k, k ≤ M → f k < M)
    (hinj : ∀ i j, i < j → j ≤ M → f i ≠ f j) : False := by
  have hnodup : ((List.range (M + 1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun _ hb hab => hinj _ _ hab (Nat.le_of_lt_succ (List.mem_range.mp hb)))
      List.pairwise_lt_range
  have hsub : (List.range (M + 1)).map f ⊆ List.range M := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hlt k (Nat.le_of_lt_succ (List.mem_range.mp hk)))
  have hlen := hnodup.length_le_of_subset hsub
  rw [List.length_map, List.length_range, List.length_range] at hlen
  exact Nat.not_succ_le_self M hlen

/-- **A run from a feasible dictionary whose variables are below `N` has
fewer than `2 ^ N` iterations.** Its `n + 1` bases are distinct sets of
variables below `N`. -/
theorem IsRun.length_lt {z : Var} {n N : Nat} {D : Nat → Dict} {E L : Nat → Var}
    (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) (hN : (D 0).VarsBelow N) : n < 2 ^ N := by
  refine Nat.lt_of_not_le fun hle => ?_
  refine not_injective_of_lt (M := 2 ^ N) (fun k => basisCode (D k) N)
    (fun k _ => basisCode_lt _ _) fun i j hij hj heq => ?_
  refine hrun.basis_ne_of_lt hf hij (Nat.le_trans hj hle) fun v => ?_
  by_cases hv : v < N
  · exact mem_iff_of_basisCode_eq heq hv
  · exact iff_of_false
      (fun h => hv ((hrun.varsBelow hN (by omega)).lt_of_mem h))
      (fun h => hv ((hrun.varsBelow hN (by omega)).lt_of_mem h))

end Counting

/-! ## 6. `simplexPivot` terminates

A run of the loop that reports `.outOfFuel` with fuel `n` made `n` pivoting
iterations. A run from a feasible dictionary cannot make `2 ^ N` of them. -/

section Terminates

/-- A sequence with one more element in front. -/
def seqCons {α : Type} (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | k + 1 => f k

/-- `pivot` does not report `.outOfFuel`: its errors are the two "impossible"
ones. -/
theorem pivot_ne_outOfFuel (l e : Var) (d : Dict) : pivot l e d ≠ .error .outOfFuel := by
  intro h
  cases hrow : d[l]? with
  | none =>
    rw [pivot_eq_error_basic l e d hrow] at h
    cases h
  | some row =>
    cases hc : row.varMapSum[e]? with
    | none =>
      rw [pivot_eq_error_nonbasic l e d row hrow hc] at h
      cases h
    | some c =>
      rw [pivot_eq_ok hrow hc] at h
      cases h

/-- **A run that is out of fuel made as many pivots as it had fuel.** On any
dictionary, feasible or not. -/
theorem exists_isRun_of_outOfFuel {fuel : Nat} {z : Var} {d : Dict}
    (h : simplexPivot fuel z d = .error .outOfFuel) :
    ∃ (D : Nat → Dict) (E L : Nat → Var), D 0 = d ∧ IsRun z fuel D E L := by
  induction fuel generalizing d with
  | zero =>
    exact ⟨fun _ => d, fun _ => 0, fun _ => 0, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ fuel ih =>
    cases hz : d[z]? with
    | none =>
      rw [simplexPivot_succ_of_missing hz] at h
      cases h
    | some rowz =>
      cases he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
      | none =>
        rw [simplexPivot_succ_of_optimal hz he] at h
        cases h
      | some e =>
        cases hl : simplexPivot.ratioTest z d e with
        | none =>
          rw [simplexPivot_succ_of_unbounded hz he hl] at h
          cases h
        | some l =>
          rw [simplexPivot_succ_of_pivot hz he hl] at h
          cases hpiv : pivot l e d with
          | error err =>
            rw [hpiv, error_bind] at h
            cases h
            exact absurd hpiv (pivot_ne_outOfFuel l e d)
          | ok d' =>
            rw [hpiv, ok_bind] at h
            obtain ⟨D, E, L, hD0, hrun⟩ := ih h
            rw [← hD0] at hpiv
            refine ⟨seqCons d D, seqCons e E, seqCons l L, rfl, fun k hk => ?_⟩
            cases k with
            | zero => exact (show PivotStep z d e l (D 0) from ⟨rowz, hz, he, hl, hpiv⟩)
            | succ k => exact hrun k (Nat.lt_of_succ_lt_succ hk)

/-- **`simplexPivot` answers with fuel `2 ^ N`** on a feasible dictionary with
its objective row whose variables are all below `N`. -/
theorem simplexPivot_terminates_of_varsBelow {z : Var} {d : Dict} {N : Nat} (hf : d.Feasible z)
    (hz : z ∈ d) (hN : d.VarsBelow N) : ∃ r, simplexPivot (2 ^ N) z d = .ok r := by
  cases h : simplexPivot (2 ^ N) z d with
  | ok r => exact ⟨r, rfl⟩
  | error err =>
    have herr := simplexPivot_error hf hz h
    rw [herr] at h
    obtain ⟨D, E, L, hD0, hrun⟩ := exists_isRun_of_outOfFuel h
    rw [← hD0] at hf hN
    exact absurd (hrun.length_lt hf hN) (Nat.lt_irrefl _)

/-- **`simplexPivot` terminates** on every feasible dictionary with its
objective row: with enough fuel it answers. -/
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r := by
  obtain ⟨N, hN⟩ := d.exists_varsBelow
  exact ⟨2 ^ N, simplexPivot_terminates_of_varsBelow hf hz hN⟩

end Terminates

end Linear.Simplex

/-- The statement the brief asks for, and that `proof/sound` takes as the
hypothesis of `solve_correct_of_simplexPivot`, word for word. -/
example : ∀ (z : Linear.Simplex.Var) (d : Linear.Simplex.Dict) (_hf : d.Feasible z) (_hz : z ∈ d),
    ∃ fuel r, Linear.Simplex.simplexPivot fuel z d = .ok r :=
  Linear.Simplex.simplexPivot_terminates

#print axioms Linear.Simplex.simplexPivot_terminates
#print axioms Linear.Simplex.simplexPivot_terminates_of_varsBelow
#print axioms Linear.Simplex.IsRun.basis_ne_of_lt
#print axioms Linear.Simplex.Dict.coeff_eq_evalLinear_direction

/-! # Reviewer's composition (plan review round 1, proof/bland)

The hypothesis of `solve_correct_of_simplexPivot` closed with `simplexPivot_terminates`, the
total solver the termination spec names as the end result, and a walk over what the results
depend on. Scratch style. -/

namespace Linear.Simplex

/-- **Total correctness of the fueled solver, with no hypothesis.** -/
theorem solve_correct : Correct solve :=
  solve_correct_of_simplexPivot simplexPivot_terminates

/-- The `terminates` field on its own. -/
theorem solve_terminates : Terminates solve :=
  terminates_of_simplexPivot simplexPivot_terminates

/-- The solver without fuel: tries fuel 1, 2, 4, ... and returns the first answer. -/
def twoPhaseSimplexTotal : TotalSolver :=
  SpecTerminationSanity.totalByDoubling solve solve_correct.terminates solve_correct.monotone

/-- **The end result of the termination spec**: the total solver is sound. -/
theorem twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver :=
  SpecTerminationSanity.sound_totalByDoubling solve_correct

/-- The total solver gives the answer of the fueled one, whatever fuel that one had. -/
theorem twoPhaseSimplexTotal_agrees {fuel : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {result : SimplexResult}
    (h : solve fuel domainMap objs constraints = some result) :
    twoPhaseSimplexTotal domainMap objs constraints = result := by
  obtain ⟨fuel', hf⟩ := SpecTerminationSanity.totalByDoubling_is_an_answer solve
    solve_correct.terminates solve_correct.monotone domainMap objs constraints
  exact SpecTerminationSanity.answer_unique solve_correct.monotone hf h

/-- The same, from an answer of `twoPhaseSimplex` itself. -/
theorem twoPhaseSimplexTotal_eq_of_twoPhaseSimplex_eq_ok {fuel : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .ok result) :
    twoPhaseSimplexTotal domainMap objs constraints = result :=
  twoPhaseSimplexTotal_agrees (solve_eq_some_iff.mpr h)

/-- Every problem has exactly the answer of the total solver, from some fuel on. -/
theorem exists_fuel_twoPhaseSimplex_eq_ok (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    ∃ fuel, ∀ fuel', fuel ≤ fuel' →
      twoPhaseSimplex fuel' domainMap objs constraints =
        .ok (twoPhaseSimplexTotal domainMap objs constraints) := by
  obtain ⟨fuel, hf⟩ := SpecTerminationSanity.totalByDoubling_is_an_answer solve
    solve_correct.terminates solve_correct.monotone domainMap objs constraints
  exact ⟨fuel, fun fuel' hle =>
    twoPhaseSimplex_eq_ok_of_le hle (solve_eq_some_iff.mp hf)⟩

end Linear.Simplex

/-! ## The statements, with nothing opened -/

example : Linear.Simplex.Correct Linear.Simplex.solve := Linear.Simplex.solve_correct
example : Linear.Simplex.Sound
    (Linear.Simplex.TotalSolver.toSolver Linear.Simplex.twoPhaseSimplexTotal) :=
  Linear.Simplex.twoPhaseSimplexTotal_sound

#print axioms Linear.Simplex.simplexPivot_terminates
#print axioms Linear.Simplex.solve_correct
#print axioms Linear.Simplex.solve_terminates
#print axioms Linear.Simplex.twoPhaseSimplexTotal
#print axioms Linear.Simplex.twoPhaseSimplexTotal_sound
#print axioms Linear.Simplex.twoPhaseSimplexTotal_agrees
#print axioms Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok

/-! ## The total solver runs

max x1 + x2 subject to x1 + x2 ≤ 4, x1 ≤ 3, x1, x2 ≥ 0; then an infeasible system; then an
unbounded one. -/

section Runs
open Linear.Simplex Std

def reviewDomains : VarDomainMap := ⟨TreeMap.ofList [(1, nonNegative), (2, nonNegative)]⟩
def reviewExpr (l : List (Var × SimplexNum)) : VarLitMapSum := TreeMap.ofList l

def reviewShow (r : SimplexResult) : String :=
  let outcome (o : OptimisationOutcome) : String :=
    match o with
    | .optimal m => s!"optimal {repr m.toList}"
    | .unbounded => "unbounded"
  s!"feasible: {r.feasibleSystem.isSome}; " ++
    String.intercalate "; " (r.objectiveResults.map (fun o => outcome o.outcome))

#eval reviewShow (twoPhaseSimplexTotal reviewDomains [.max (reviewExpr [(1, 1), (2, 1)])]
  [.leq (reviewExpr [(1, 1), (2, 1)]) 4, .leq (reviewExpr [(1, 1)]) 3])
#eval reviewShow (twoPhaseSimplexTotal reviewDomains [.max (reviewExpr [(1, 1)])]
  [.leq (reviewExpr [(1, 1), (2, 1)]) 4, .geq (reviewExpr [(1, 1)]) 5])
#eval reviewShow (twoPhaseSimplexTotal reviewDomains [.max (reviewExpr [(1, 1)]),
    .min (reviewExpr [(1, 1), (2, 2)])]
  [.geq (reviewExpr [(1, 1), (2, 1)]) 1])
-- the same problem through the fueled solver, for comparison
#eval (solve 1000 reviewDomains [.max (reviewExpr [(1, 1), (2, 1)])]
  [.leq (reviewExpr [(1, 1), (2, 1)]) 4, .leq (reviewExpr [(1, 1)]) 3]).map reviewShow

end Runs

/-! ## What the results depend on -/

section ReviewWalk
open Lean Elab Command Meta

def reviewUsedConsts (ci : ConstantInfo) : Array Name :=
  let v := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v

def reviewModuleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => toString env.header.moduleNames[idx.toNat]!
  | none => "THIS FILE"

/-- The transitive closure of the constants a declaration uses, in its type and its value:
every axiom in it, every `opaque` declared in this file, the count per module, and the
constants of this file. -/
elab "#review_closure " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut visited : NameSet := {}
  let mut stack := #[root]
  let mut locals : Array Name := #[]
  let mut mods : Std.HashMap Name Nat := {}
  let mut axioms : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut unsafes : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    match ci with
    | .axiomInfo _ => axioms := axioms.push n
    | .opaqueInfo _ => if (env.getModuleIdxFor? n).isNone then opaques := opaques.push n
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then unsafes := unsafes.push n
    match env.getModuleIdxFor? n with
    | none => unless n.isInternalDetail do locals := locals.push n
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      let key := if m.getRoot == `Linear then m else m.getRoot
      mods := mods.insert key (mods.getD key 0 + 1)
    for u in reviewUsedConsts ci do
      stack := stack.push u
  let mut out := s!"closure of {root}: {visited.size} constants\n"
  out := out ++ s!"axioms: {axioms.qsort (fun a b => a.toString < b.toString)}\n"
  out := out ++ s!"opaque constants declared in this file: {opaques}\n"
  out := out ++ s!"unsafe or partial constants: {unsafes}\n"
  -- the axioms `sorry` and `native_decide` leave behind, by name (a name that does not exist
  -- in this toolchain is simply not in the closure; every axiom is listed above in any case)
  let marks := [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler,
    `Lean.reduceBool, `Lean.reduceNat]
  out := out ++ s!"of sorryAx / native_decide constants in the closure: {marks.filter visited.contains}\n"
  for (m, k) in mods.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    out := out ++ s!"  module {m}: {k}\n"
  out := out ++ s!"declared in this file (not internal): {locals.size}\n"
  for n in locals.qsort (fun a b => a.toString < b.toString) do
    out := out ++ s!"  {n}\n"
  logInfo out

/-- The type of a declaration and where each constant in it comes from. -/
elab "#review_type " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some ci := env.find? n | throwError "unknown constant"
  let ty ← liftTermElabM (do return toString (← Meta.ppExpr ci.type))
  let mut out := s!"{n} : {ty}\nconstants of the statement:\n"
  for c in ci.type.getUsedConstants.qsort (fun a b => a.toString < b.toString) do
    out := out ++ s!"  {c}  [{reviewModuleOf env c}]\n"
  logInfo out

/-- Every declaration of this file, tested for shadowing: is there a declaration of an
imported module with the same name once the namespace `Linear.Simplex` is dropped (root
namespace), or under `Std` (which the files open), or under another namespace of the
library? And which declarations of this file are instances? -/
elab "#review_shadowing" : command => do
  let env ← getEnv
  let locals := env.constants.map₂.foldl (fun acc n _ => acc.push n) (#[] : Array Name)
  let user := locals.filter (fun n => !n.isInternalDetail)
  let mut hits : Array String := #[]
  let mut insts : Array Name := #[]
  for n in user do
    if Lean.Meta.isInstanceCore env n then insts := insts.push n
    let rest := n.replacePrefix `Linear.Simplex Name.anonymous
    if rest == n then continue
    for pre in [Name.anonymous, `Std, `Linear, `Linear.Simplex.SpecSanity,
        `Linear.Simplex.SpecTerminationSanity, `Std.TreeMap, `Nat, `List, `Rat] do
      let cand := pre ++ rest
      if cand != n && (env.find? cand).isSome then
        hits := hits.push s!"{n} vs {cand} [{reviewModuleOf env cand}]"
  logInfo s!"declarations of this file (not internal): {user.size}\ninstances among them: {insts}\nsame short name elsewhere: {hits}"

end ReviewWalk

#review_type Linear.Simplex.simplexPivot_terminates
#review_type Linear.Simplex.solve_correct
#review_type Linear.Simplex.twoPhaseSimplexTotal_sound
#review_closure Linear.Simplex.simplexPivot_terminates
#review_closure Linear.Simplex.solve_correct
#review_closure Linear.Simplex.twoPhaseSimplexTotal_sound
#review_shadowing
