import Lean
import Linear

/-!
# Final review, point 2: the inventory, with proofs

`Inventory.lean` of the termination review hashes the type of every constant of `Linear.*`
and the value of every definition. It does not hash proofs. This file does: for every
constant, a 64-bit hash of its type and of its value, where the value of a theorem is its
proof term. Binder names and `mdata` are ignored, as the kernel ignores them. Run on the base
and on the reviewed commit and compare: a theorem whose line is the same on both sides has
the same statement and the same proof term.

    nix develop -c lake env lean docs/process/proof-total/review-scratch/ProofHashes.lean
-/

open Lean Elab Command

/-- A structural 64-bit hash of a term, memoised so that shared subterms are visited once. -/
partial def finalHash (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some v := (← get)[e]? then return v
  let v ← match e with
    | .bvar i => pure (mixHash 1 (hash i))
    | .fvar id => pure (mixHash 2 (hash id.name))
    | .mvar id => pure (mixHash 3 (hash id.name))
    | .sort l => pure (mixHash 4 (hash (toString l)))
    | .const n ls => pure (mixHash 5 (mixHash (hash n) (hash (toString ls))))
    | .app f a => do pure (mixHash 6 (mixHash (← finalHash f) (← finalHash a)))
    | .lam _ t b _ => do pure (mixHash 7 (mixHash (← finalHash t) (← finalHash b)))
    | .forallE _ t b _ => do pure (mixHash 8 (mixHash (← finalHash t) (← finalHash b)))
    | .letE _ t v b _ => do
      pure (mixHash 9 (mixHash (← finalHash t) (mixHash (← finalHash v) (← finalHash b))))
    | .lit (.natVal n) => pure (mixHash 10 (hash n))
    | .lit (.strVal s) => pure (mixHash 11 (hash s))
    | .mdata _ e => finalHash e
    | .proj s i e => do pure (mixHash 12 (mixHash (hash s) (mixHash (hash i) (← finalHash e))))
  modify (·.insert e v)
  return v

def finalKind : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

elab "#final_proof_hashes" : command => do
  let env ← getEnv
  let mut lines : Array String := #[]
  let mut memo : Std.HashMap Expr UInt64 := {}
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless m.getRoot == `Linear do continue
    let (ty, memo') := (finalHash ci.type).run memo
    memo := memo'
    let value? : Option Expr := match ci with
      | .defnInfo d => some d.value
      | .thmInfo d => some d.value
      | .opaqueInfo d => some d.value
      | _ => none
    let mut val := "-"
    if let some v := value? then
      let (h, memo') := (finalHash v).run memo
      memo := memo'
      val := toString h
    lines := lines.push s!"{m}\t{n}\t{finalKind ci}\t{ty}\t{val}"
  IO.println (String.intercalate "\n" (lines.qsort (· < ·)).toList)

#final_proof_hashes
