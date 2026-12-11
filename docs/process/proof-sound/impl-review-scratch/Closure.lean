import Lean
import Linear

/-!
Implementation review of `proof/sound` (round 1), points 1 and 2. Reviewer's scratch.

    nix develop -c lake env lean docs/process/proof-sound/impl-review-scratch/Closure.lean

Works on the kernel terms of the built library, not on the text.
-/

open Lean Elab Command Meta

namespace Review

def used (ci : ConstantInfo) : Array Name :=
  let v := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v

/-- What a reader has to unfold to read a statement: types everywhere, values of definitions,
constructors of inductives. Proofs (values of theorems) are not read. -/
def usedForReading (ci : ConstantInfo) : Array Name :=
  let v := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v

def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "AXIOM"
  | .opaqueInfo _ => "OPAQUE" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `«this file»

def closure (env : Environment) (roots : Array Name) (next : ConstantInfo → Array Name) :
    NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    for u in next ci do
      stack := stack.push u
  return visited

def sortNames (a : Array Name) : Array Name := a.qsort (fun x y => x.toString < y.toString)

/-- `#review_closure c`: everything the proof of `c` depends on. -/
elab "#review_closure " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let all := closure env #[root] used
  let mut bad : Array Name := #[]
  let mut mods : Std.HashMap Name Nat := {}
  let mut proofDefs : Array String := #[]
  let mut sorryLike : Array Name := #[]
  for n in all.toArray do
    let some ci := env.find? n | continue
    match ci with
    | .axiomInfo _ => bad := bad.push n
    | .opaqueInfo _ => if (moduleOf env n).getRoot == `Linear then bad := bad.push n
    | _ => pure ()
    if ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "Lean.reduceBool"].contains
        n.toString then
      sorryLike := sorryLike.push n
    let m := moduleOf env n
    let key := if m.getRoot == `Linear then m else m.getRoot
    mods := mods.insert key (mods.getD key 0 + 1)
    if (`Linear.Simplex.Proofs).isPrefixOf m && !n.isInternalDetail then
      match ci with
      | .defnInfo _ | .inductInfo _ | .opaqueInfo _ =>
        proofDefs := proofDefs.push s!"{m}: {kind ci} {n}"
      | _ => pure ()
  let mut out := s!"== closure of {root}: {all.size} constants\n"
  out := out ++ s!"axioms, and opaque constants of Linear: {sortNames bad}\n"
  out := out ++ s!"sorryAx / ofReduceBool / trustCompiler / reduceBool: {sortNames sorryLike}\n"
  for (m, k) in mods.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    out := out ++ s!"  module {m}: {k}\n"
  out := out ++ s!"definitions of the proof files used somewhere in the proof: {proofDefs.size}\n"
  for s in proofDefs.qsort (· < ·) do
    out := out ++ s!"  {s}\n"
  logInfo out

/-- `#review_statement c`: every constant of `Linear` a reader has to know to read the
statement of `c`, by module. -/
elab "#review_statement " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some rci := env.find? root | throwError "unknown"
  let all := closure env rci.type.getUsedConstants usedForReading
  let mut rows : Array String := #[]
  let mut thms : Array Name := #[]
  for n in all.toArray do
    let some ci := env.find? n | continue
    let m := moduleOf env n
    if m.getRoot == `Linear && !n.isInternalDetail then
      match ci with
      | .ctorInfo _ | .recInfo _ => pure ()
      | .thmInfo _ => thms := thms.push n
      | _ => rows := rows.push s!"{m}: {kind ci} {n}"
  let mut out := s!"== statement of {root} : {← liftTermElabM <| ppExpr rci.type}\n"
  out := out ++ s!"constants of Linear it is written with ({rows.size}; proofs appearing in it: {sortNames thms}):\n"
  for s in rows.qsort (· < ·) do
    out := out ++ s!"  {s}\n"
  logInfo out

/-- `#review_inventory`: everything the three new modules declare, and the types of their
theorems (for the comparison with the agreed statements). -/
elab "#review_inventory" : command => do
  let env ← getEnv
  let newMods := [`Linear.Simplex.Proofs.PhaseTwo, `Linear.Simplex.Proofs.Sound,
    `Linear.Simplex.Proofs.Termination]
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if newMods.contains (moduleOf env n) || n == `Linear.Simplex.foldr_induction then
      names := names.push n
  let mut out := "== inventory\n"
  let mut counts : Std.HashMap String Nat := {}
  let mut dump := ""
  for n in sortNames names do
    let some ci := env.find? n | continue
    if n.isInternalDetail then
      counts := counts.insert "internal" (counts.getD "internal" 0 + 1)
      continue
    let key := s!"{moduleOf env n} {kind ci}"
    counts := counts.insert key (counts.getD key 0 + 1)
    unless ci matches .thmInfo _ do out := out ++ s!"NOT A THEOREM: {kind ci} {n}\n"
    let ty ← liftTermElabM <| ppExpr ci.type
    dump := dump ++ s!"TYPE {n} #{ci.type.hash} levels {ci.levelParams}\n{ty}\n"
  for (k, c) in counts.toArray.qsort (fun a b => a.1 < b.1) do
    out := out ++ s!"  {k}: {c}\n"
  let insts := ((instanceExtension.getState env).instanceNames.toList.map (·.1)).filter
    (fun n => newMods.contains (moduleOf env n))
  out := out ++ s!"instances declared in the new modules: {insts}\n"
  let simps := names.filter (fun n => (simpExtension.getState env).lemmaNames.contains (.decl n))
  out := out ++ s!"simp lemmas among them: {simps}\n"
  logInfo (out ++ dump)

end Review

open Linear.Simplex

#check (solve_sound : ∀ fuel : Nat, Linear.Simplex.Sound (Linear.Simplex.solve fuel))
#print axioms solve_sound
#print axioms twoPhaseSimplex_error
#print axioms terminates_of_simplexPivot
#print axioms solve_correct_of_simplexPivot

#review_statement solve_sound
#review_statement twoPhaseSimplex_error
#review_statement terminates_of_simplexPivot
#review_statement solve_correct_of_simplexPivot

#review_closure solve_sound
#review_closure twoPhaseSimplex_error
#review_closure terminates_of_simplexPivot
#review_closure solve_correct_of_simplexPivot

#review_inventory
