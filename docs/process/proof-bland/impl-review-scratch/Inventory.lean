import Lean
import Linear

/-! # Reviewer's inventory (implementation review, point 3, kernel level)

Every constant of every module `Linear.*`, with its module, its kind, a hash of its type and,
for a definition, a hash of its value (binder names the user did not write are normalised, as
in `Dump.lean.in`). Run on the base and on the reviewed commit; the difference of the two
listings is what the branch added or changed, as the kernel sees it. Proofs are not hashed:
a theorem is its statement. -/

open Lean Elab Command

partial def reviewCleanBinders : Expr → Expr
  | .forallE n t b bi => .forallE (clean n) (reviewCleanBinders t) (reviewCleanBinders b) bi
  | .lam n t b bi => .lam (clean n) (reviewCleanBinders t) (reviewCleanBinders b) bi
  | .letE n t v b nd =>
    .letE (clean n) (reviewCleanBinders t) (reviewCleanBinders v) (reviewCleanBinders b) nd
  | .app f a => .app (reviewCleanBinders f) (reviewCleanBinders a)
  | .mdata d e => .mdata d (reviewCleanBinders e)
  | .proj s i e => .proj s i (reviewCleanBinders e)
  | e => e
where clean (n : Name) : Name := if n.hasMacroScopes then `generated else n

def reviewKind : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

elab "#review_inventory" : command => do
  let env ← getEnv
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless m.getRoot == `Linear do continue
    let ty := hash (toString (repr (reviewCleanBinders ci.type)))
    let val := match ci with
      | .defnInfo d => toString (hash (toString (repr (reviewCleanBinders d.value))))
      | _ => "-"
    lines := lines.push s!"{m}\t{n}\t{reviewKind ci}\t{ty}\t{val}"
  IO.println (String.intercalate "\n" (lines.qsort (· < ·)).toList)

#review_inventory
