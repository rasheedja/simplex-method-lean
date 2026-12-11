import Lean
import Linear

/-!
# Reviewer's walk (implementation review, point 1)

The two theorems of the branch, as the library has them: the agreed statement, what each
statement is written with, the kernel closure of each (axioms, `opaque` constants of the
library, unsafe or partial constants), and an audit of the declarations the branch added
(instances, `simp` lemmas, reducibility, `implemented_by`, `extern`, protected or private
names).

    nix develop -c lake env lean docs/process/proof-bland/impl-review-scratch/Walk.lean
-/

/-! ## The agreed statements, with nothing opened

The first is the statement of the planner brief, as a `∀`: the hypothesis of
`terminates_of_simplexPivot` and `solve_correct_of_simplexPivot`. -/

example : ∀ (z : Linear.Simplex.Var) (d : Linear.Simplex.Dict), Linear.Simplex.Dict.Feasible z d →
    z ∈ d → ∃ fuel r, Linear.Simplex.simplexPivot fuel z d = .ok r :=
  Linear.Simplex.simplexPivot_terminates

example : ∀ (z : Linear.Simplex.Var) (d : Linear.Simplex.Dict) (N : Nat),
    Linear.Simplex.Dict.Feasible z d → z ∈ d → Linear.Simplex.Dict.VarsBelow N d →
    ∃ r, Linear.Simplex.simplexPivot (2 ^ N) z d = .ok r :=
  fun _ _ _ hf hz hN => Linear.Simplex.simplexPivot_terminates_of_varsBelow hf hz hN

#print axioms Linear.Simplex.simplexPivot_terminates
#print axioms Linear.Simplex.simplexPivot_terminates_of_varsBelow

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

def reviewModuleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `«this file»

/-- The type of a declaration and where each constant in it comes from, followed through
the definitions of the library (so `Dict.Feasible` brings `Dict.WellFormed` and `coeff`). -/
elab "#review_type " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some ci := env.find? n | throwError "unknown constant"
  let ty ← liftTermElabM (do return toString (← Meta.ppExpr ci.type))
  let mut out := s!"{n} : {ty}\nconstants of the statement:\n"
  for c in ci.type.getUsedConstants.qsort (fun a b => a.toString < b.toString) do
    out := out ++ s!"  {c}  [{reviewModuleOf env c}]\n"
  -- the library constants the statement rests on, through definitions
  let mut visited : NameSet := {}
  let mut stack := ci.type.getUsedConstants
  let mut lib : Array String := #[]
  while !stack.isEmpty do
    let m := stack.back!
    stack := stack.pop
    if visited.contains m then continue
    visited := visited.insert m
    let some ci' := env.find? m | continue
    let md := reviewModuleOf env m
    if md.getRoot == `Linear && !m.isInternalDetail then lib := lib.push s!"{m}  [{md}]"
    if md.getRoot == `Linear then
      let v := match ci' with
        | .defnInfo d => d.value.getUsedConstants
        | .inductInfo d => d.ctors.toArray
        | _ => #[]
      stack := stack ++ ci'.type.getUsedConstants ++ v
  out := out ++ "library constants it rests on, through definitions:\n"
  for l in lib.qsort (· < ·) do
    out := out ++ s!"  {l}\n"
  logInfo out

/-- The transitive closure of the constants a declaration uses, in its type and its value. -/
elab "#review_closure " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut visited : NameSet := {}
  let mut stack := #[root]
  let mut mods : Std.HashMap Name Nat := {}
  let mut axioms : Array Name := #[]
  let mut libOpaques : Array Name := #[]
  let mut unsafes : Array Name := #[]
  let mut fromBranch : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    let m := reviewModuleOf env n
    match ci with
    | .axiomInfo _ => axioms := axioms.push n
    | .opaqueInfo _ => if m.getRoot == `Linear || m == `«this file» then libOpaques := libOpaques.push n
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then unsafes := unsafes.push n
    let key := if m.getRoot == `Linear then m else m.getRoot
    mods := mods.insert key (mods.getD key 0 + 1)
    if (m == `Linear.Simplex.Proofs.Bland || m == `Linear.Simplex.Proofs.SimplexPivotTermination)
        && !n.isInternalDetail then
      fromBranch := fromBranch.push n
    for u in reviewUsedConsts ci do
      stack := stack.push u
  let mut out := s!"closure of {root}: {visited.size} constants\n"
  out := out ++ s!"axioms: {axioms.qsort (fun a b => a.toString < b.toString)}\n"
  out := out ++ s!"opaque constants of the library or of this file: {libOpaques}\n"
  out := out ++ s!"unsafe or partial constants: {unsafes}\n"
  for (m, k) in mods.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    out := out ++ s!"  module {m}: {k}\n"
  out := out ++ s!"named declarations of the two new files in it: {fromBranch.size}\n"
  logInfo out

/-- Every named declaration of the given modules, and the four lemmas added to the shared
files: its kind and anything that makes it more than a plain theorem or definition. -/
elab "#review_audit" : command => do
  let env ← getEnv
  let simps ← liftCoreM getSimpTheorems
  let shared := [`Linear.Simplex.not_mul_pos_of_pos_of_neg, `Linear.Simplex.neg_of_mul_pos_of_nonpos,
    `Linear.Simplex.exists_mul_pos_of_evalLinear_pos, `Linear.Simplex.le_of_minKey?_filter_eq_some]
  let mut counts : Std.HashMap String Nat := {}
  let mut flags : Array String := #[]
  let mut total := 0
  for (n, ci) in env.constants.map₁.toList do
    let m := reviewModuleOf env n
    let inNew := m == `Linear.Simplex.Proofs.Bland || m == `Linear.Simplex.Proofs.SimplexPivotTermination
    unless (inNew && !n.isInternalDetail) || shared.contains n do continue
    total := total + 1
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | _ => "other"
    let key := s!"{m}: {kind}"
    counts := counts.insert key (counts.getD key 0 + 1)
    let mut fs : Array String := #[]
    if Lean.Meta.isInstanceCore env n then fs := fs.push "instance"
    if simps.isLemma (.decl n) then fs := fs.push "simp"
    match getReducibilityStatusCore env n with
    | .semireducible => pure ()   -- the default: no reducibility attribute
    | .reducible => fs := fs.push "reducible"
    | .irreducible => fs := fs.push "irreducible"
    | _ => fs := fs.push "other reducibility"
    if (Lean.Compiler.getImplementedBy? env n).isSome then fs := fs.push "implemented_by"
    if Lean.isExtern env n then fs := fs.push "extern"
    if isProtected env n then fs := fs.push "protected"
    if isPrivateName n then fs := fs.push "private"
    if ci.isUnsafe then fs := fs.push "unsafe"
    if ci.isPartial then fs := fs.push "partial"
    unless fs.isEmpty do flags := flags.push s!"{n}: {fs}"
  let mut out := s!"declarations audited: {total}\n"
  for (k, c) in counts.toArray.qsort (fun a b => a.1 < b.1) do
    out := out ++ s!"  {k}: {c}\n"
  out := out ++ s!"with an attribute or modifier (instance, simp, reducibility, implemented_by, extern, protected, private, unsafe, partial): {flags}\n"
  logInfo out

end ReviewWalk

#review_type Linear.Simplex.simplexPivot_terminates
#review_type Linear.Simplex.simplexPivot_terminates_of_varsBelow
#review_closure Linear.Simplex.simplexPivot_terminates
#review_closure Linear.Simplex.simplexPivot_terminates_of_varsBelow
#review_audit
