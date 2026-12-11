import Lean
import Linear

/-!
# Reviewer's composition (implementation review, point 4)

From the library alone, at the reviewed commit: `solve_correct : Correct solve` with no
hypothesis, the total solver and its theorems, their axioms, what their statements are
written with, and a walk over what they depend on. Nothing of the termination proof is in
this file: `simplexPivot_terminates` is the library's. The text from `namespace` on is
`review-scratch/Tail.lean.in` of the plan review, unchanged.

    nix develop -c lake env lean docs/process/proof-bland/impl-review-scratch/Total.lean
-/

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
