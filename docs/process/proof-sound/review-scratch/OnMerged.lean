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

/-- An objective whose keys are reserved does not have the objective variable as a key. -/
theorem FeasibleSystem.Represents.objectiveVar_not_mem (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) : fs.objectiveVar ∉ obj.objective :=
  fun hm => (h.fresh _ (Or.inl (hkeys _ hm))).2.2 rfl

/-- **The dictionary phase two starts on is feasible.** It has its objective row, by
`TreeMap.mem_insert_self`. -/
theorem FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
    (h : fs.Represents reserved cs) (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) :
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
theorem FeasibleSystem.Represents.of_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {x : Assignment}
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
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {y : Assignment} (hy : NonnegSolution cs y) :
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
      obtain ⟨h1, h2, h3⟩ := h.fresh v (Or.inl (hkeys v ((mem_signedObjective obj v).mp hv)))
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
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y := by
  obtain ⟨d', hsp, hdisp⟩ := optimizeFeasibleSystem_eq_ok_optimal.mp hrun
  obtain ⟨m', hm', hread⟩ := exists_displayResults_eq_optimal obj fs.slackVars fs.artificialVars
    fs.objectiveVar d'
  obtain rfl : m' = m := OptimisationOutcome.optimal.inj (hm'.symm.trans hdisp)
  obtain ⟨rowz', -, -, -, hpoint, hval, hbound⟩ :=
    simplexPivot_optimal (h.feasible_insert_phase2ObjectiveRow hkeys) hsp
  obtain ⟨hcs, hz⟩ := h.of_feasiblePoint_phase2 hkeys hpoint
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
        obtain ⟨h1, h2, h3⟩ := h.fresh v (Or.inl (hkeys v hv))
        exact hagree v h1 h2 h3
    obtain ⟨x, hx, hxz⟩ := h.exists_feasiblePoint_phase2 hkeys hy
    have hb := hbound x hx
    rw [hxz, ← hval, hz, evalLinear_signedObjective, evalLinear_signedObjective, ← hvalm] at hb
    rw [noWorse_iff]
    split <;> simp_all <;> grind

/-- **"Unbounded" is true.** Solutions of the problem beat every bound. -/
theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound := by
  have hsp := optimizeFeasibleSystem_eq_ok_unbounded.mp hrun
  obtain ⟨y, hy, hlt⟩ := simplexPivot_unbounded (h.feasible_insert_phase2ObjectiveRow hkeys) hsp
    (if isMax obj then bound else -bound)
  obtain ⟨hcs, hz⟩ := h.of_feasiblePoint_phase2 hkeys hy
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
        have h3 := (h.fresh v (Or.inl (hkeys v hv))).2.2
        simp [h3]
    rw [hz, evalLinear_signedObjective] at hlt
    rw [beats_iff, hval]
    split <;> simp_all <;> grind

/-- **The only error of phase two is running out of fuel.** -/
theorem optimizeFeasibleSystem_error (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel :=
  simplexPivot_error (h.feasible_insert_phase2ObjectiveRow hkeys) TreeMap.mem_insert_self
    (optimizeFeasibleSystem_eq_error.mp hrun)

/-- **The form termination needs.** Phase two answers with every fuel with which its one run
of `simplexPivot` answers. The dictionary of that run is feasible, has its objective row, and
is fixed by the feasible system and the objective before the fuel is chosen. -/
theorem exists_dict_optimizeFeasibleSystem_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) :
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
  obtain ⟨hcs, h0, hbest⟩ := optimizeFeasibleSystem_optimal h (hres obj hobj) hrun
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
    let ⟨y, ⟨h0, hcs⟩, hbeat⟩ := optimizeFeasibleSystem_unbounded h hkeys hrun bound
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

/-- **`Sound.optimal` and `Sound.keys`.** -/
theorem twoPhaseSimplex_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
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
  optimal := fun _ _ _ _ hs _ hr _ hm => (twoPhaseSimplex_optimal (solve_eq_some_iff.mp hs) hr hm).1
  keys := fun _ _ _ _ hs _ hr _ hm => (twoPhaseSimplex_optimal (solve_eq_some_iff.mp hs) hr hm).2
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
      (hres tObj (List.of_mem_zip hpair).2) hone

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
        exists_dict_optimizeFeasibleSystem_ok hrep (hres tObj (List.of_mem_zip hpair).2)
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

open Linear.Simplex in
#print axioms solve_sound
open Linear.Simplex in
#print axioms terminates_of_simplexPivot
open Linear.Simplex in
#print axioms solve_correct_of_simplexPivot
open Linear.Simplex in
#print axioms optimizeFeasibleSystem_optimal
open Linear.Simplex in
#print axioms optimizeFeasibleSystem_unbounded
open Linear.Simplex in
#print axioms optimizeFeasibleSystem_error
open Linear.Simplex in
#print axioms exists_dict_optimizeFeasibleSystem_ok
open Linear.Simplex in
#print axioms twoPhaseSimplex_error

/-! # Reviewer's check: the same closure listing, on the merged libraries

Here nothing of phase one is declared in this file, so every constant `solve_sound` depends on
that is "declared in this file" is this branch's own work. -/

section ReviewCheck
open Lean Elab Command Meta

def reviewUsed' (ci : ConstantInfo) : Array Name :=
  let v := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v

elab "#review_closure' " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut visited : NameSet := {}
  let mut stack := #[root]
  let mut locals : Array Name := #[]
  let mut mods : Std.HashMap Name Nat := {}
  let mut bad : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    match ci with
    | .axiomInfo _ => bad := bad.push n
    | .opaqueInfo _ => if env.getModuleIdxFor? n |>.isNone then bad := bad.push n
    | _ => pure ()
    match env.getModuleIdxFor? n with
    | none => unless n.isInternalDetail do locals := locals.push n
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      let key := if m.getRoot == `Linear then m else m.getRoot
      mods := mods.insert key (mods.getD key 0 + 1)
    for u in reviewUsed' ci do
      stack := stack.push u
  let mut out := s!"closure of {root}: {visited.size} constants\naxioms and local opaques: {bad}\n"
  for (m, k) in mods.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    out := out ++ s!"  module {m}: {k}\n"
  out := out ++ s!"declared in this file (not internal): {locals.size}\n"
  for n in locals.qsort (fun a b => a.toString < b.toString) do
    out := out ++ s!"  {n}\n"
  logInfo out

end ReviewCheck

open Linear.Simplex in
#check (solve_sound : ∀ fuel : Nat, Linear.Simplex.Sound (Linear.Simplex.solve fuel))
open Linear.Simplex in
#review_closure' solve_sound
open Linear.Simplex in
#review_closure' solve_correct_of_simplexPivot

/-! The statement `proof/bland` has been briefed to prove (its planner brief, 10 December 2026),
as a hypothesis: a term of exactly that type closes the hypothesis of both conditional
theorems, with nothing in between. -/
example
    (simplexPivot_terminates : ∀ (z : Linear.Simplex.Var) (d : Linear.Simplex.Dict)
      (_hf : d.Feasible z) (_hz : z ∈ d), ∃ fuel r, Linear.Simplex.simplexPivot fuel z d = .ok r) :
    Linear.Simplex.Correct Linear.Simplex.solve :=
  Linear.Simplex.solve_correct_of_simplexPivot simplexPivot_terminates
