import Linear

/-! Stage 2 check (implementor X): every statement of Part B of the plan, with Revision 2
item 2 (the field name) and item 3 (`phaseOneFinish_error`), restated as the plan prints it
and closed by the library theorem; then the axioms of every theorem of
`Proofs/PhaseOneFinish.lean`.

    nix develop -c lake env lean docs/process/proof-phase-one/impl-check/Stage2Check.lean

Expected: exit 0, no error, no warning, and only `#print axioms` lines. -/

set_option autoImplicit false

namespace Linear.Simplex

open Std

section
variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}
  {start fs : FeasibleSystem} {d : Dict} {z v : Var} {row : DictValue} {x : Assignment}
  {arts : List Var}

-- The helper definitions, in the plan's form.
example (ks : TreeSet Var) (d : Dict) :
    stripRows ks d = d.map (fun _ row => { row with varMapSum := withoutKeys row.varMapSum ks }) :=
  rfl
example (start : FeasibleSystem) :
    phase1System start = start.dict.insert start.objectiveVar
      (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars) := rfl
example (z : Var) (arts : List Var) (d₀ d : Dict) (h1 : d.Feasible z) (h2 : z ∈ d)
    (h3 : ∀ x, (∀ a ∈ arts, x a = 0) → (d.Sat x ↔ d₀.Sat x))
    (h4 : ∀ a ∈ arts, ∀ row, d[a]? = some row → row.constant = 0) : RemoveInv z arts d₀ d :=
  ⟨h1, h2, h3, h4⟩

-- B1
example (ks : TreeSet Var) (d : Dict) (v : Var) :
    (stripRows ks d)[v]?
      = d[v]?.map (fun row => { row with varMapSum := withoutKeys row.varMapSum ks }) :=
  getElem?_stripRows ks d v
example (ks : TreeSet Var) (d : Dict) (v : Var) : v ∈ stripRows ks d ↔ v ∈ d :=
  mem_stripRows ks d v
example (hwf : d.WellFormed) (ks : TreeSet Var) : (Linear.Simplex.stripRows ks d).WellFormed :=
  hwf.stripRows ks
example (hf : d.Feasible z) (ks : TreeSet Var) : (Linear.Simplex.stripRows ks d).Feasible z :=
  hf.stripRows ks
example (ks : TreeSet Var) (d : Dict) (x : Assignment)
    (hx : ∀ v ∈ ks, x v = 0) : (stripRows ks d).Sat x ↔ d.Sat x := sat_stripRows_iff ks d x hx

-- B2
example {p : Var × DictValue} :
    p ∈ (restrictKeys d (TreeSet.ofList arts)).toList ↔ d[p.1]? = some p.2 ∧ p.1 ∈ arts :=
  mem_toList_restrictKeys_ofList
example (hwf : d.WellFormed) (hmem : ∀ a ∈ arts, a ∈ d) {x : Assignment} (hs : d.Sat x) :
    (runPhaseOne.createArtificialObjectiveRow d arts).value x
      = -((restrictKeys d (TreeSet.ofList arts)).toList.map (fun p => x p.1)).sum :=
  value_createArtificialObjectiveRow hwf hmem hs
example {v : Var}
    (h : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    coeff (runPhaseOne.createArtificialObjectiveRow d arts).varMapSum v = 0 :=
  coeff_createArtificialObjectiveRow_eq_zero h

-- B3
example (h : IsPhaseOneStart reserved cs start) :
    coeff (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).varMapSum
      start.objectiveVar = 0 := h.artRow_coeff_objective
example (h : IsPhaseOneStart reserved cs start) :
    (phase1System start).Feasible start.objectiveVar := h.feasible_phase1System
example (h : IsPhaseOneStart reserved cs start) (x : Assignment) :
    (phase1System start).Sat x ↔
      x start.objectiveVar
          = (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).value x ∧
        start.dict.Sat x := h.sat_phase1System_iff x
example (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hs : (phase1System start).Sat x) :
    x start.objectiveVar
      = -((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
          (fun p => x p.1)).sum := h.objective_eq hs
example (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hn : ∀ v, v ≠ start.objectiveVar → 0 ≤ x v) :
    0 ≤ ((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
          (fun p => x p.1)).sum := h.sum_nonneg hn
example (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hx : (phase1System start).FeasiblePoint start.objectiveVar x) : x start.objectiveVar ≤ 0 :=
  h.objective_nonpos hx
example (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hx : (phase1System start).FeasiblePoint start.objectiveVar x)
    (hzero : x start.objectiveVar = 0) : ∀ a ∈ start.artificialVars, x a = 0 :=
  h.artificial_eq_zero hx hzero
example (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hs : (phase1System start).Sat x) (hart : ∀ a ∈ start.artificialVars, x a = 0) :
    x start.objectiveVar = 0 := h.objective_eq_zero hs hart
example (h : IsPhaseOneStart reserved cs start) {y : Assignment}
    (hy : NonnegSolution cs y) :
    ∃ x, (phase1System start).FeasiblePoint start.objectiveVar x ∧
      (∀ a ∈ start.artificialVars, x a = 0) ∧
      ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar →
        x v = y v := h.exists_feasiblePoint hy

-- B4
example (h : IsPhaseOneStart reserved cs start) {d₂ : Dict}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok (some d₂)) :
    ∃ rowz, d₂[start.objectiveVar]? = some rowz ∧
      (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧ rowz.constant ≤ 0 ∧
      (rowz.constant < 0 → ∀ y, ¬ NonnegSolution cs y) ∧
      (rowz.constant = 0 → RemoveInv start.objectiveVar start.artificialVars d₂ d₂) :=
  h.verdict hrun
example (h : IsPhaseOneStart reserved cs start)
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok none) : False :=
  h.not_unbounded hrun

-- B5
example {row : VarLitMapSum} {S : TreeSet Var} {e : Var}
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = some e) :
    e ∉ S ∧ ∃ c, row[e]? = some c ∧ c ≠ 0 := removeBasic_select_some h
example {row : VarLitMapSum} {S : TreeSet Var} {x : Assignment}
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = none)
    (hx : ∀ v ∈ S, x v = 0) : evalLinear row x = 0 := removeBasic_select_none h hx
example {d₀ d : Dict} {a : Var} (hz : z ∉ arts) (ha : a ∈ arts)
    (hinv : RemoveInv z arts d₀ d) :
    ∃ d', runPhaseOne.removeArtificialBasics.removeBasic (TreeSet.ofList arts) d a = .ok d' ∧
      RemoveInv z arts d₀ d' ∧ a ∉ d' ∧ ∀ b ∈ arts, b ∉ d → b ∉ d' :=
  removeBasic_step hz ha hinv
example {d₀ d : Dict} (hz : z ∉ arts) (hinv : RemoveInv z arts d₀ d) :
    ∃ d', arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic (TreeSet.ofList arts)) d
        = .ok d' ∧ RemoveInv z arts d₀ d' ∧ ∀ a ∈ arts, a ∉ d' := foldlM_removeBasic hz hinv

-- B6
example (h : IsPhaseOneStart reserved cs start)
    (he : start.artificialVars.isEmpty = true) : start.Represents reserved cs :=
  h.represents_of_isEmpty he
example (h : IsPhaseOneStart reserved cs start) {d₂ d₃ : Dict}
    (hsat₂ : ∀ x, d₂.Sat x ↔ (phase1System start).Sat x)
    (hinv : RemoveInv start.objectiveVar start.artificialVars d₂ d₃)
    (hnot : ∀ a ∈ start.artificialVars, a ∉ d₃) :
    FeasibleSystem.Represents
      { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
        slackVars := start.slackVars
        artificialVars := start.artificialVars
        objectiveVar := start.objectiveVar } reserved cs :=
  h.represents_of_removeInv hsat₂ hinv hnot

-- B7
example (arts : List Var) (S : TreeSet Var) (d : Dict) :
    runPhaseOne.removeArtificialBasics arts S d
      = arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic S) d >>=
          fun w => pure (stripRows S w) := removeArtificialBasics_eq arts S d
example (hne : start.artificialVars.isEmpty = false) {d₂ : Dict}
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
          "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)") :=
  phaseOneFinish_of_some hne hrun hz
example (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    (start.artificialVars = [] ∧ fs = start) ∨
      (start.artificialVars ≠ [] ∧ ∃ d₂ d₃,
        (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧
        RemoveInv start.objectiveVar start.artificialVars d₂ d₃ ∧
        (∀ a ∈ start.artificialVars, a ∉ d₃) ∧
        fs = { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
               slackVars := start.slackVars
               artificialVars := start.artificialVars
               objectiveVar := start.objectiveVar }) := phaseOneFinish_eq_some h hrun
example (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) : fs.Represents reserved cs :=
  phaseOneFinish_some h hrun
example (h : IsPhaseOneStart reserved cs start)
    {fs : FeasibleSystem} (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] := phaseOneFinish_objective_mem_iff h hrun
example (h : IsPhaseOneStart reserved cs start)
    (hrun : phaseOneFinish fuel start = .ok none) (y : Assignment) : ¬ NonnegSolution cs y :=
  phaseOneFinish_none h hrun y
-- Revision 2 item 3
example (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel :=
  phaseOneFinish_error h hrun

end

end Linear.Simplex

open Linear.Simplex in
#print axioms DictValue.value_withoutKeys_of_assignment_eq_zero
open Linear.Simplex in
#print axioms DictValue.value_withoutKeys
open Linear.Simplex in
#print axioms getElem?_stripRows
open Linear.Simplex in
#print axioms getElem?_stripRows_eq_some_iff
open Linear.Simplex in
#print axioms mem_stripRows
open Linear.Simplex in
#print axioms Dict.WellFormed.stripRows
open Linear.Simplex in
#print axioms Dict.Feasible.stripRows
open Linear.Simplex in
#print axioms sat_stripRows_iff
open Linear.Simplex in
#print axioms exists_sat_of_sat_erase_stripRows
open Linear.Simplex in
#print axioms mem_toList_restrictKeys_ofList
open Linear.Simplex in
#print axioms value_createArtificialObjectiveRow
open Linear.Simplex in
#print axioms coeff_createArtificialObjectiveRow_eq_zero
open Linear.Simplex in
#print axioms IsPhaseOneStart.artRow_coeff_objective
open Linear.Simplex in
#print axioms IsPhaseOneStart.feasible_phase1System
open Linear.Simplex in
#print axioms IsPhaseOneStart.sat_phase1System_iff
open Linear.Simplex in
#print axioms IsPhaseOneStart.objective_eq
open Linear.Simplex in
#print axioms IsPhaseOneStart.sum_nonneg
open Linear.Simplex in
#print axioms IsPhaseOneStart.objective_nonpos
open Linear.Simplex in
#print axioms IsPhaseOneStart.artificial_eq_zero
open Linear.Simplex in
#print axioms IsPhaseOneStart.objective_eq_zero
open Linear.Simplex in
#print axioms IsPhaseOneStart.exists_feasiblePoint
open Linear.Simplex in
#print axioms removeBasic_select_some
open Linear.Simplex in
#print axioms removeBasic_select_none
open Linear.Simplex in
#print axioms value_eq_zero_of_removeBasic_select_none
open Linear.Simplex in
#print axioms removeBasic_step
open Linear.Simplex in
#print axioms foldlM_removeBasic
open Linear.Simplex in
#print axioms IsPhaseOneStart.verdict
open Linear.Simplex in
#print axioms IsPhaseOneStart.not_unbounded
open Linear.Simplex in
#print axioms IsPhaseOneStart.represents_of_isEmpty
open Linear.Simplex in
#print axioms IsPhaseOneStart.represents_of_removeInv
open Linear.Simplex in
#print axioms removeArtificialBasics_eq
open Linear.Simplex in
#print axioms phaseOneFinish_of_isEmpty
open Linear.Simplex in
#print axioms phaseOneFinish_of_error
open Linear.Simplex in
#print axioms phaseOneFinish_of_none
open Linear.Simplex in
#print axioms phaseOneFinish_of_some
open Linear.Simplex in
#print axioms phaseOneFinish_cases
open Linear.Simplex in
#print axioms phaseOneFinish_eq_some
open Linear.Simplex in
#print axioms phaseOneFinish_some
open Linear.Simplex in
#print axioms phaseOneFinish_objective_mem_iff
open Linear.Simplex in
#print axioms phaseOneFinish_none
open Linear.Simplex in
#print axioms phaseOneFinish_error
