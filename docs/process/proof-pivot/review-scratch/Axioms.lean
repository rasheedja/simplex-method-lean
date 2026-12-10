import Lean
import Linear

/-!
Review round 1 (proof/pivot), item 3: axioms.

    nix develop -c lake env lean docs/process/proof-pivot/review-scratch/Axioms.lean

Two checks, written independently of `impl-check/Axioms.lean`:

1. `#print axioms` for a sample of my choice: the definitions, the main theorems, the deepest
   helpers, and the counterexamples.
2. A walk over every constant the two modules add to the environment, auxiliary ones included.
   It reports how many there are of each kind, any `axiom`, `opaque` or unsafe constant, and
   any constant that depends on an axiom other than the three standard ones.

Expected: the sample lines, all `[propext, Classical.choice, Quot.sound]` or fewer, then a
summary ending in `nothing outside propext, Classical.choice, Quot.sound`.
-/

open Linear.Simplex

#print axioms DictValue.value
#print axioms Dict.Sat
#print axioms Dict.WellFormed
#print axioms Dict.extend
#print axioms Dict.WellFormedKeys
#print axioms pivot_eq_ok_iff
#print axioms getElem?_updatedRows
#print axioms mem_updatedRows
#print axioms coeff_pivotEnteringRow
#print axioms coeff_substitute
#print axioms value_pivotEnteringRow
#print axioms value_substitute
#print axioms sat_updatedRows_iff
#print axioms pivot_sat_iff
#print axioms pivot_sat_iff_of_wellFormed
#print axioms pivot_wellFormed
#print axioms pivot_wellFormedKeys
#print axioms pivot_constant
#print axioms Dict.sat_extend
#print axioms Dict.eq_of_sat_of_agree
#print axioms Dict.row_eq_of_sat_iff
#print axioms PivotCounterexamples.hc0_needed_mp
#print axioms PivotCounterexamples.hc0_needed_mpr
#print axioms PivotCounterexamples.hl_needed_mp
#print axioms PivotCounterexamples.hl_needed_mpr
#print axioms PivotCounterexamples.he_needed

open Lean Elab Command in
elab "#walk_new_modules" : command => do
  let env ← getEnv
  let wanted : Array Name := #[`Linear.Simplex.Proofs.Dict, `Linear.Simplex.Proofs.Pivot]
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut defs : Nat := 0
  let mut others : Nat := 0
  let mut suspicious : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless wanted.contains modName do continue
    match info with
    | .thmInfo _ => theorems := theorems + 1
    | .defnInfo v =>
      defs := defs + 1
      if v.safety != .safe then suspicious := suspicious.push s!"{name}: not a safe definition"
    | .axiomInfo _ => suspicious := suspicious.push s!"{name}: axiom"
    | .opaqueInfo _ => suspicious := suspicious.push s!"{name}: opaque"
    | _ => others := others + 1
    let axs ← liftCoreM (collectAxioms name)
    for a in axs do
      unless standard.contains a do
        suspicious := suspicious.push s!"{name}: depends on {a}"
  logInfo m!"{theorems} theorems, {defs} definitions, {others} other constants in \
    Proofs/Dict.lean and Proofs/Pivot.lean"
  if suspicious.isEmpty then
    logInfo "nothing outside propext, Classical.choice, Quot.sound"
  else
    for s in suspicious do logError s

#walk_new_modules
