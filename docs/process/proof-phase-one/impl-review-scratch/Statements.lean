import Lean
import Linear

/-!
Reviewer's check of `proof/phase-one` at 969ac82 (review brief, items 1 to 3).

    nix develop -c lake env lean docs/process/proof-phase-one/impl-review-scratch/Statements.lean

1. The definitions: each is compared with the agreed text (`plan.md` with Revision 2), the
   computing ones by `rfl` against a copy of the plan's text, the structures field by field.
2. The four main theorems and the interface between the halves, restated and closed with the
   library theorem.
3. The two uses the next branches make of them.
4. Axioms of the main theorems and of a sample, and a walk over every declaration of the nine
   files this branch touched.
5. The reading path: which declarations of this project the statements of the four main
   theorems depend on.

Expected output: the `#print axioms` lines and the two reports of parts 4 and 5; no error.
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

/-! ## 1. The definitions -/

example (cs : List PolyConstraint) (y : Assignment) :
    NonnegSolution cs y = ((∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y) := rfl

/-- `Represents`: exactly the seven agreed fields, in the agreed order, under the agreed names. -/
example (fs : FeasibleSystem) (reserved : TreeSet Var) (cs : List PolyConstraint)
    (feasible : Dict.Feasible fs.objectiveVar fs.dict)
    (coeff_objective_eq_zero : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
      coeff row.varMapSum fs.objectiveVar = 0)
    (fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar)
    (artificial_not_mem : ∀ a ∈ fs.artificialVars, a ∉ fs.dict)
    (artificial_not_key : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
      ∀ a ∈ fs.artificialVars, a ∉ row.varMapSum)
    (extend : ∀ y, NonnegSolution cs y →
      ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
        ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v)
    (restrict : ∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
      ∀ c ∈ cs, c.Holds x) :
    fs.Represents reserved cs :=
  { feasible, coeff_objective_eq_zero, fresh, artificial_not_mem, artificial_not_key, extend,
    restrict }

/-- And nothing more is in it: the seven projections have the agreed types. -/
example (fs : FeasibleSystem) (reserved : TreeSet Var) (cs : List PolyConstraint)
    (h : fs.Represents reserved cs) :
    Dict.Feasible fs.objectiveVar fs.dict ∧
    (∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
      coeff row.varMapSum fs.objectiveVar = 0) ∧
    (∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) ∧
    (∀ a ∈ fs.artificialVars, a ∉ fs.dict) ∧
    (∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
      ∀ a ∈ fs.artificialVars, a ∉ row.varMapSum) ∧
    (∀ y, NonnegSolution cs y →
      ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
        ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v) ∧
    (∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
      ∀ c ∈ cs, c.Holds x) :=
  ⟨h.feasible, h.coeff_objective_eq_zero, h.fresh, h.artificial_not_mem, h.artificial_not_key,
    h.extend, h.restrict⟩

/-- The plan's text of `phaseOneStart` (`plan.md:137-152`). -/
def planPhaseOneStart (reservedVars : TreeSet Var) (unsimplifiedSystem : List PolyConstraint) :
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

example : @phaseOneStart = @planPhaseOneStart := rfl

/-- The plan's text of `phaseOneFinish` (`plan.md:155-187`). -/
def planPhaseOneFinish (fuel : Nat) (start : FeasibleSystem) :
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

example : @phaseOneFinish = @planPhaseOneFinish := rfl

example (fuel : Nat) (reservedVars : TreeSet Var) (unsimplifiedSystem : List PolyConstraint) :
    runPhaseOne fuel reservedVars unsimplifiedSystem
      = phaseOneStart reservedVars unsimplifiedSystem >>= phaseOneFinish fuel :=
  runPhaseOne_eq fuel reservedVars unsimplifiedSystem

/-- `IsPhaseOneStart`: exactly the eight agreed fields. -/
example (reserved : TreeSet Var) (cs : List PolyConstraint) (start : FeasibleSystem) :
    IsPhaseOneStart reserved cs start ↔
      Dict.Feasible start.objectiveVar start.dict ∧
      start.objectiveVar ∉ start.dict ∧
      (∀ (v : Var) (row : DictValue), start.dict[v]? = some row →
        coeff row.varMapSum start.objectiveVar = 0) ∧
      (∀ a ∈ start.artificialVars, a ∈ start.dict) ∧
      start.objectiveVar ∉ start.artificialVars ∧
      (∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
        v ∉ start.slackVars ∧ v ∉ start.artificialVars ∧ v ≠ start.objectiveVar) ∧
      (∀ y, NonnegSolution cs y →
        ∃ x, start.dict.Sat x ∧ (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) ∧
          (∀ a ∈ start.artificialVars, x a = 0) ∧
          ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar →
            x v = y v) ∧
      (∀ x, start.dict.Sat x → (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) →
        (∀ a ∈ start.artificialVars, x a = 0) → ∀ c ∈ cs, c.Holds x) :=
  ⟨fun h => ⟨h.feasible, h.objective_not_mem, h.coeff_objective_eq_zero, h.artificial_mem,
      h.objective_not_artificial, h.fresh, h.extend, h.restrict⟩,
    fun ⟨feasible, objective_not_mem, coeff_objective_eq_zero, artificial_mem,
      objective_not_artificial, fresh, extend, restrict⟩ =>
      { feasible, objective_not_mem, coeff_objective_eq_zero, artificial_mem,
        objective_not_artificial, fresh, extend, restrict }⟩

/-! The helper definitions, against the plan's forms (`plan.md:224-264`). -/

example : @stripRows = fun (ks : TreeSet Var) (d : Dict) =>
    d.map (fun _ row => { row with varMapSum := withoutKeys row.varMapSum ks }) := rfl

example (start : FeasibleSystem) : phase1System start =
    start.dict.insert start.objectiveVar
      (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars) := rfl

example (z : Var) (arts : List Var) (d₀ d : Dict) :
    RemoveInv z arts d₀ d ↔
      d.Feasible z ∧ z ∈ d ∧ (∀ x, (∀ a ∈ arts, x a = 0) → (d.Sat x ↔ d₀.Sat x)) ∧
      (∀ a ∈ arts, ∀ row, d[a]? = some row → row.constant = 0) :=
  ⟨fun h => ⟨h.feasible, h.objective_mem, h.sat_iff, h.constant_eq_zero⟩,
    fun ⟨feasible, objective_mem, sat_iff, constant_eq_zero⟩ =>
      { feasible, objective_mem, sat_iff, constant_eq_zero }⟩

example : @IsStd = fun (c : PolyConstraint) (e : Option Var × PolyConstraint) =>
    ∃ k, e = (runPhaseOne.systemInStandardForm.toStandardEquation k c).2 := rfl

example : @WellShaped = fun (e : Option Var × PolyConstraint) =>
    e.2 = .eq e.2.lhs e.2.rhs ∧ ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0 := rfl

example (r : SimplexNum) : artCoeff r = if r ≥ 0 then 1 else -1 := rfl

example : @IsRow = fun (m m' : Var) (e : Option Var × PolyConstraint)
      (t : Var × Option Var × TableauRow) =>
    WellShaped e ∧ runPhaseOne.systemWithArtificialVars.toTableauRow m e = .ok (m', t) := rfl

example (b : Var) (row : TableauRow) : dictRow b row =
    { varMapSum := (row.lhs.erase b).map (fun _ c => (-c) / ((row.lhs[b]?).getD 1))
      constant := row.rhs / ((row.lhs[b]?).getD 1) } := rfl

example : @SlackCompat = fun (e e' : Option Var × PolyConstraint) =>
    (∀ s, e.1 = some s → s ∉ e'.2.lhs) ∧ (∀ s, e'.1 = some s → s ∉ e.2.lhs) := rfl

example : @RowCompat = fun (t t' : Var × Option Var × TableauRow) =>
    t.1 ∉ t'.2.2.lhs ∧ t'.1 ∉ t.2.2.lhs := rfl

example (built : List (Var × Option Var × TableauRow)) : tableauOf built =
    TreeMap.ofList (built.map (fun t => (t.1, t.2.2))) := rfl

/-- `stripRows` and `dictRow` are the solver's own maps, as the doc comments say. -/
example (arts : List Var) (S : TreeSet Var) (d : Dict) :
    runPhaseOne.removeArtificialBasics arts S d
      = arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic S) d >>=
          fun w => pure (stripRows S w) := rfl

example (t : Tableau) : tableauInDictionaryForm t = t.map dictRow := rfl

/-! ## 2. The four main theorems, and the interface between the halves -/

section Main

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}

example (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y :=
  findFeasibleSolutionReserving_none h y

example {fs : FeasibleSystem} (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs :=
  findFeasibleSolutionReserving_some h

example {err : SolverError} (h : findFeasibleSolutionReserving fuel reserved cs = .error err) :
    err = .outOfFuel :=
  findFeasibleSolutionReserving_error h

example (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o :=
  exists_dict_findFeasibleSolutionReserving_ok reserved cs

/-- The same with nothing implicit and every name written in full: the function is the
solver's, and the only hypothesis is the run. -/
example : ∀ (fuel : Nat) (reserved : Std.TreeSet Linear.Simplex.Var compare)
    (cs : List Linear.Simplex.PolyConstraint),
    Linear.Simplex.findFeasibleSolutionReserving fuel reserved cs = Except.ok none →
      ∀ y : Linear.Simplex.Assignment, ¬ Linear.Simplex.NonnegSolution cs y :=
  fun _ _ _ h y => Linear.Simplex.findFeasibleSolutionReserving_none h y

example : ∀ (fuel : Nat) (reserved : Std.TreeSet Linear.Simplex.Var compare)
    (cs : List Linear.Simplex.PolyConstraint) (fs : Linear.Simplex.FeasibleSystem),
    Linear.Simplex.findFeasibleSolutionReserving fuel reserved cs = Except.ok (some fs) →
      Linear.Simplex.FeasibleSystem.Represents fs reserved cs :=
  fun _ _ _ _ h => Linear.Simplex.findFeasibleSolutionReserving_some h

example : ∀ (fuel : Nat) (reserved : Std.TreeSet Linear.Simplex.Var compare)
    (cs : List Linear.Simplex.PolyConstraint) (err : Linear.Simplex.SolverError),
    Linear.Simplex.findFeasibleSolutionReserving fuel reserved cs = Except.error err →
      err = Linear.Simplex.SolverError.outOfFuel :=
  fun _ _ _ _ h => Linear.Simplex.findFeasibleSolutionReserving_error h

/-- The other Part C deliverables. -/
example (hcs : contradictingConstantConstraints cs = []) {fs : FeasibleSystem}
    (h : runPhaseOne fuel reserved cs = .ok (some fs)) : fs.Represents reserved cs :=
  runPhaseOne_some hcs h

example (hcs : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reserved cs = .ok none) (y : Assignment) : ¬ NonnegSolution cs y :=
  runPhaseOne_none hcs h y

example (hcs : contradictingConstantConstraints cs = []) {err : SolverError}
    (h : runPhaseOne fuel reserved cs = .error err) : err = .outOfFuel :=
  runPhaseOne_error hcs h

example (hcs : contradictingConstantConstraints cs = []) :
    findFeasibleSolutionReserving fuel reserved cs = runPhaseOne fuel reserved cs :=
  findFeasibleSolutionReserving_eq_of_nil hcs

example (hcs : contradictingConstantConstraints cs ≠ []) :
    findFeasibleSolutionReserving fuel reserved cs = .ok none :=
  findFeasibleSolutionReserving_eq_of_ne_nil hcs

example {fs : FeasibleSystem} (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] :=
  findFeasibleSolutionReserving_objective_mem_iff h

example (h : findFeasibleSolution fuel cs = .ok none) (y : Assignment) : ¬ NonnegSolution cs y :=
  findFeasibleSolution_none h y

example {fs : FeasibleSystem} (h : findFeasibleSolution fuel cs = .ok (some fs)) :
    fs.Represents ∅ cs :=
  findFeasibleSolution_some h

example {fs : FeasibleSystem} (h : findFeasibleSolution fuel cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] :=
  findFeasibleSolution_objective_mem_iff h

example {err : SolverError} (h : findFeasibleSolution fuel cs = .error err) : err = .outOfFuel :=
  findFeasibleSolution_error h

end Main

section Interface

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem}

example (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start :=
  phaseOneStart_ok reserved cs

example (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start :=
  phaseOneStart_spec hcs h

example (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) : fs.Represents reserved cs :=
  phaseOneFinish_some h hrun

example (h : IsPhaseOneStart reserved cs start)
    (hrun : phaseOneFinish fuel start = .ok none) (y : Assignment) : ¬ NonnegSolution cs y :=
  phaseOneFinish_none h hrun y

example (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel :=
  phaseOneFinish_error h hrun

example (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] :=
  phaseOneFinish_objective_mem_iff h hrun

end Interface

/-! ## 3. The two uses -/

/-- "Feasible" gives a solution. -/
example {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint} {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    ∃ y, (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y :=
  (findFeasibleSolutionReserving_some h).exists_nonnegSolution

/-- Termination of phase one from "`simplexPivot` stops", as a hypothesis. -/
example
    (hstop : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d → ∃ fuel r, simplexPivot fuel z d = .ok r)
    (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ fuel o, findFeasibleSolutionReserving fuel reserved cs = .ok o := by
  obtain ⟨z, d, hf, hz, hok⟩ := exists_dict_findFeasibleSolutionReserving_ok reserved cs
  obtain ⟨fuel, r, hr⟩ := hstop z d hf hz
  exact ⟨fuel, hok fuel ⟨r, hr⟩⟩

/-- A candidate `findFeasibleSolution` form of the fourth main theorem (finding 1). -/
example (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolution fuel cs = .ok o :=
  exists_dict_findFeasibleSolutionReserving_ok ∅ cs

end Linear.Simplex

/-! ## 4. Axioms -/

open Linear.Simplex in
#print axioms findFeasibleSolutionReserving_none
open Linear.Simplex in
#print axioms findFeasibleSolutionReserving_some
open Linear.Simplex in
#print axioms findFeasibleSolutionReserving_error
open Linear.Simplex in
#print axioms exists_dict_findFeasibleSolutionReserving_ok
-- a sample: one from each new file and each shared file
open Linear.Simplex in
#print axioms runPhaseOne_eq
open Linear.Simplex in
#print axioms FeasibleSystem.Represents.exists_nonnegSolution
open Linear.Simplex in
#print axioms phaseOneStart_spec
open Linear.Simplex in
#print axioms phaseOneStart_ok
open Linear.Simplex in
#print axioms phaseOneFinish_cases
open Linear.Simplex in
#print axioms removeBasic_step
open Linear.Simplex in
#print axioms IsPhaseOneStart.represents_of_removeInv
open Linear.Simplex in
#print axioms IsRow.facts
open Linear.Simplex in
#print axioms tableauRows_pairwise
open Linear.Simplex in
#print axioms Dict.sat_insert_update
open Linear.Simplex in
#print axioms Dict.Feasible.insert_objective
open Linear.Simplex in
#print axioms foldlM_eq_ok_of_forall_mem
open Linear.Simplex in
#print axioms mem_ofList_iff

-- Every declaration Lean recorded for the nine files this branch touched.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let modules : List Name :=
    [`Linear.Simplex.Proofs.PhaseOneDefs, `Linear.Simplex.Proofs.PhaseOneFinish,
     `Linear.Simplex.Proofs.PhaseOneRows, `Linear.Simplex.Proofs.PhaseOneStart,
     `Linear.Simplex.Proofs.PhaseOne, `Linear.Simplex.Proofs.Dict,
     `Linear.Simplex.Proofs.Feasible, `Linear.Simplex.Proofs.ExceptLemmas,
     `Linear.Simplex.Proofs.MapLemmas]
  for m in modules do
    let mut count := 0
    let mut bad : Array (Name × Array Name) := #[]
    let mut odd : Array Name := #[]
    for (name, info) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[idx.toNat]! == m do continue
      count := count + 1
      -- no axiom, opaque constant or unsafe/partial declaration is declared in the module
      match info with
      | .axiomInfo _ | .opaqueInfo _ => odd := odd.push name
      | _ => if info.isUnsafe || info.isPartial then odd := odd.push name
      let axioms ← collectAxioms name
      unless axioms.all (allowed.contains ·) do bad := bad.push (name, axioms)
    unless bad.isEmpty && odd.isEmpty do
      throwError "{m}: other axioms {bad}; axiom/opaque/unsafe/partial declarations {odd}"
    IO.println s!"{m}: {count} declarations, standard axioms only, none axiom/opaque/unsafe/partial"

/-! ## 5. The reading path of the four main theorems

The declarations of this project that the *statements* depend on: the constants of the type,
and through the type and the body of every definition and structure among them (not through
proofs). A helper definition of the proofs must not be among them. -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mains := [``Linear.Simplex.findFeasibleSolutionReserving_none,
    ``Linear.Simplex.findFeasibleSolutionReserving_some,
    ``Linear.Simplex.findFeasibleSolutionReserving_error,
    ``Linear.Simplex.exists_dict_findFeasibleSolutionReserving_ok]
  let moduleOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!
  for main in mains do
    let some ci := env.find? main | throwError "missing {main}"
    let mut seen : NameSet := {}
    let mut todo : Array Name := ci.type.getUsedConstants
    let mut fuel := 100000
    while !todo.isEmpty && fuel > 0 do
      fuel := fuel - 1
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      let some m := moduleOf n | continue
      unless (`Linear).isPrefixOf m do continue
      seen := seen.insert n
      let some c := env.find? n | continue
      todo := todo ++ c.type.getUsedConstants
      match c with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo i => todo := todo ++ i.ctors.toArray
      | _ => pure ()
    let mut byModule : Std.TreeMap String (Array String) := {}
    for n in seen.toList do
      if n.isInternalDetail then continue
      let some m := moduleOf n | continue
      byModule := byModule.insert m.toString ((byModule.getD m.toString #[]).push n.toString)
    IO.println s!"== {main}"
    for (m, ns) in byModule.toList do
      if (m.splitOn "Proofs").length > 1 then
        IO.println s!"  {m}: {ns.qsort (· < ·)}"
      else
        IO.println s!"  {m}: {ns.size} declarations"
    let helpers := [``Linear.Simplex.phaseOneStart, ``Linear.Simplex.phaseOneFinish,
      ``Linear.Simplex.IsPhaseOneStart, ``Linear.Simplex.stripRows, ``Linear.Simplex.RemoveInv,
      ``Linear.Simplex.IsStd, ``Linear.Simplex.WellShaped, ``Linear.Simplex.IsRow,
      ``Linear.Simplex.SlackCompat, ``Linear.Simplex.RowCompat]
    for h in helpers do
      if seen.contains h then throwError "{main} mentions the helper {h}"
