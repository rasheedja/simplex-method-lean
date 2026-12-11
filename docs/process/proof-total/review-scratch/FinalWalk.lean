import Lean
import Linear

/-!
# Final review, point 1: the final theorems

For each of the six theorems the brief names, and for `solve_terminates` and the definition
`twoPhaseSimplexTotal`:

* the statement, written out with nothing opened, accepted by Lean as the type of the
  library's constant;
* what the statement is written with, and the module each constant comes from;
* the kernel closure (type and value, transitively): every axiom, every `opaque` of the
  library, every unsafe or partial constant, and the marks `sorry` and `native_decide` leave;
* an audit of every constant of `Linear.*`, not only the added ones: axioms, opaques, unsafe,
  partial, `implemented_by`, `extern`, instances, `simp` lemmas, reducibility.

    nix develop -c lake env lean docs/process/proof-total/review-scratch/FinalWalk.lean
-/

/-! ## The statements, with nothing opened -/

example : Linear.Simplex.Correct Linear.Simplex.solve := Linear.Simplex.solve_correct

example : Linear.Simplex.Terminates Linear.Simplex.solve := Linear.Simplex.solve_terminates

example : Linear.Simplex.Sound
    (Linear.Simplex.TotalSolver.toSolver Linear.Simplex.twoPhaseSimplexTotal) :=
  Linear.Simplex.twoPhaseSimplexTotal_sound

example : ∀ (fuel : Nat) (domainMap : Linear.Simplex.VarDomainMap)
    (objs : List Linear.Simplex.ObjectiveFunction)
    (constraints : List Linear.Simplex.PolyConstraint) (result : Linear.Simplex.SimplexResult),
    Linear.Simplex.solve fuel domainMap objs constraints = some result →
    Linear.Simplex.twoPhaseSimplexTotal domainMap objs constraints = result :=
  fun _ _ _ _ _ h => Linear.Simplex.twoPhaseSimplexTotal_agrees h

example : ∀ (domainMap : Linear.Simplex.VarDomainMap)
    (objs : List Linear.Simplex.ObjectiveFunction)
    (constraints : List Linear.Simplex.PolyConstraint),
    ∃ fuel, ∀ fuel', fuel ≤ fuel' →
      Linear.Simplex.twoPhaseSimplex fuel' domainMap objs constraints =
        Except.ok (Linear.Simplex.twoPhaseSimplexTotal domainMap objs constraints) :=
  Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok

example : ∀ fuel : Nat, Linear.Simplex.Sound (Linear.Simplex.solve fuel) :=
  Linear.Simplex.solve_sound

example : ∀ (z : Linear.Simplex.Var) (d : Linear.Simplex.Dict), Linear.Simplex.Dict.Feasible z d →
    z ∈ d → ∃ fuel r, Linear.Simplex.simplexPivot fuel z d = Except.ok r :=
  Linear.Simplex.simplexPivot_terminates

-- The type of the function a user calls, and of the port, written out.
example : Linear.Simplex.VarDomainMap → List Linear.Simplex.ObjectiveFunction →
    List Linear.Simplex.PolyConstraint → Linear.Simplex.SimplexResult :=
  Linear.Simplex.twoPhaseSimplexTotal

example : Nat → Linear.Simplex.VarDomainMap → List Linear.Simplex.ObjectiveFunction →
    List Linear.Simplex.PolyConstraint →
    Except Linear.Simplex.SolverError Linear.Simplex.SimplexResult :=
  Linear.Simplex.twoPhaseSimplex

-- `solve` is `twoPhaseSimplex` with an error read as "no answer" (the README's sentence).
example (fuel : Nat) (dm : Linear.Simplex.VarDomainMap) (objs : List Linear.Simplex.ObjectiveFunction)
    (cs : List Linear.Simplex.PolyConstraint) :
    Linear.Simplex.solve fuel dm objs cs =
      match Linear.Simplex.twoPhaseSimplex fuel dm objs cs with
      | .ok r => some r
      | .error _ => none := by
  unfold Linear.Simplex.solve
  cases Linear.Simplex.twoPhaseSimplex fuel dm objs cs <;> rfl

#print axioms Linear.Simplex.solve_correct
#print axioms Linear.Simplex.solve_terminates
#print axioms Linear.Simplex.twoPhaseSimplexTotal
#print axioms Linear.Simplex.twoPhaseSimplexTotal_sound
#print axioms Linear.Simplex.twoPhaseSimplexTotal_agrees
#print axioms Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok
#print axioms Linear.Simplex.solve_sound
#print axioms Linear.Simplex.simplexPivot_terminates
#print axioms Linear.Simplex.twoPhaseSimplex_error
#print axioms Linear.Simplex.simplexPivot_terminates_of_varsBelow

section FinalWalk
open Lean Elab Command Meta

def finalUsedConsts (ci : ConstantInfo) : Array Name :=
  let v := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v

def finalModuleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `«this file»

/-- The type of a declaration, the module of each constant in it, and the library constants
the statement rests on when definitions are followed (types and values of definitions,
constructors of inductives; proofs of theorems are not followed: a theorem is its statement). -/
elab "#final_type " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some ci := env.find? n | throwError "unknown constant"
  let ty ← liftTermElabM (do return toString (← Meta.ppExpr ci.type))
  let kind := match ci with
    | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque" | _ => "other"
  let mut out := s!"{kind} {n} [{finalModuleOf env n}] : {ty}\nconstants of the statement:\n"
  for c in ci.type.getUsedConstants.qsort (fun a b => a.toString < b.toString) do
    out := out ++ s!"  {c}  [{finalModuleOf env c}]\n"
  let mut visited : NameSet := {}
  let mut stack := ci.type.getUsedConstants
  let mut lib : Std.HashMap Name (Array Name) := {}
  while !stack.isEmpty do
    let m := stack.back!
    stack := stack.pop
    if visited.contains m then continue
    visited := visited.insert m
    let some ci' := env.find? m | continue
    let md := finalModuleOf env m
    if md.getRoot == `Linear then
      if !m.isInternalDetail then lib := lib.insert md ((lib.getD md #[]).push m)
      let v := match ci' with
        | .defnInfo d => d.value.getUsedConstants
        | .inductInfo d => d.ctors.toArray
        | _ => #[]
      stack := stack ++ ci'.type.getUsedConstants ++ v
  out := out ++ "modules of the library the statement rests on, through definitions:\n"
  for (md, ns) in lib.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    out := out ++ s!"  {md}: {ns.size} named constants\n"
  logInfo out

/-- The transitive closure of the constants a declaration uses, in its type and its value. -/
elab "#final_closure " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut visited : NameSet := {}
  let mut stack := #[root]
  let mut mods : Std.HashMap Name Nat := {}
  let mut axioms : Array Name := #[]
  let mut libOpaques : Array Name := #[]
  let mut otherOpaques : Array Name := #[]
  let mut unsafes : Array Name := #[]
  let mut missing : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | missing := missing.push n; continue
    let m := finalModuleOf env n
    match ci with
    | .axiomInfo _ => axioms := axioms.push n
    | .opaqueInfo _ =>
      if m.getRoot == `Linear || m == `«this file» then libOpaques := libOpaques.push n
      else otherOpaques := otherOpaques.push n
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then unsafes := unsafes.push n
    let key := if m.getRoot == `Linear then m else m.getRoot
    mods := mods.insert key (mods.getD key 0 + 1)
    for u in finalUsedConsts ci do
      stack := stack.push u
  let marks := [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler,
    `Lean.reduceBool, `Lean.reduceNat]
  let mut out := s!"closure of {root}: {visited.size} constants\n"
  out := out ++ s!"axioms: {axioms.qsort (fun a b => a.toString < b.toString)}\n"
  out := out ++ s!"opaque constants of the library or of this file: {libOpaques}\n"
  out := out ++ s!"opaque constants of core or Std: {otherOpaques}\n"
  out := out ++ s!"unsafe or partial constants: {unsafes}\n"
  out := out ++ s!"sorryAx / native_decide marks in the closure: {marks.filter visited.contains}\n"
  out := out ++ s!"names used but not in the environment: {missing}\n"
  let mut libTotal := 0
  for (m, k) in mods.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    if m.getRoot == `Linear then libTotal := libTotal + k
    out := out ++ s!"  module {m}: {k}\n"
  out := out ++ s!"of the library: {libTotal}\n"
  logInfo out

/-- Every constant of every module `Linear.*`. -/
elab "#final_audit" : command => do
  let env ← getEnv
  let simps ← liftCoreM getSimpTheorems
  let mut kinds : Std.HashMap String Nat := {}
  let mut bad : Array String := #[]
  let mut insts : Array String := #[]
  let mut simpLemmas : Array String := #[]
  let mut redu : Array String := #[]
  let mut total := 0
  for (n, ci) in env.constants.map₁.toList do
    let m := finalModuleOf env n
    unless m.getRoot == `Linear do continue
    total := total + 1
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor" | .quotInfo _ => "quot"
    kinds := kinds.insert kind (kinds.getD kind 0 + 1)
    let mut fs : Array String := #[]
    match ci with
    | .axiomInfo _ => fs := fs.push "axiom"
    | .opaqueInfo _ => fs := fs.push "opaque"
    | _ => pure ()
    if ci.isUnsafe then fs := fs.push "unsafe"
    if ci.isPartial then fs := fs.push "partial"
    if (Lean.Compiler.getImplementedBy? env n).isSome then fs := fs.push "implemented_by"
    if Lean.isExtern env n then fs := fs.push "extern"
    unless fs.isEmpty do bad := bad.push s!"{n}: {fs}"
    if Lean.Meta.isInstanceCore env n then insts := insts.push s!"{n} [{m}]"
    if simps.isLemma (.decl n) && !n.isInternalDetail then simpLemmas := simpLemmas.push s!"{n} [{m}]"
    unless n.isInternalDetail do
      match getReducibilityStatusCore env n with
      | .semireducible => pure ()
      | .reducible => redu := redu.push s!"{n} (reducible) [{m}]"
      | .irreducible => redu := redu.push s!"{n} (irreducible) [{m}]"
      | _ => redu := redu.push s!"{n} (other) [{m}]"
  let mut out := s!"constants of Linear.*: {total}\n"
  for (k, c) in kinds.toArray.qsort (fun a b => a.1 < b.1) do
    out := out ++ s!"  {k}: {c}\n"
  out := out ++ s!"axiom, opaque, unsafe, partial, implemented_by or extern: {bad}\n"
  out := out ++ s!"instances ({insts.size}):\n"
  for i in insts.qsort (· < ·) do out := out ++ s!"  {i}\n"
  out := out ++ s!"named simp lemmas ({simpLemmas.size}):\n"
  for i in simpLemmas.qsort (· < ·) do out := out ++ s!"  {i}\n"
  out := out ++ s!"named constants with a reducibility other than the default ({redu.size}):\n"
  for i in redu.qsort (· < ·) do out := out ++ s!"  {i}\n"
  logInfo out

end FinalWalk

#final_type Linear.Simplex.solve_correct
#final_type Linear.Simplex.solve_terminates
#final_type Linear.Simplex.twoPhaseSimplexTotal
#final_type Linear.Simplex.twoPhaseSimplexTotal_sound
#final_type Linear.Simplex.twoPhaseSimplexTotal_agrees
#final_type Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok
#final_type Linear.Simplex.solve_sound
#final_type Linear.Simplex.simplexPivot_terminates

#final_closure Linear.Simplex.solve_correct
#final_closure Linear.Simplex.solve_terminates
#final_closure Linear.Simplex.twoPhaseSimplexTotal
#final_closure Linear.Simplex.twoPhaseSimplexTotal_sound
#final_closure Linear.Simplex.twoPhaseSimplexTotal_agrees
#final_closure Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok
#final_closure Linear.Simplex.solve_sound
#final_closure Linear.Simplex.simplexPivot_terminates

#final_audit
