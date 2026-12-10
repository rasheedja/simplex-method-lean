import Linear.Simplex.Proofs.LinearExpr
import Linear.Simplex.Solver.TwoPhase

/-!
# Scratch: two things about the tools

Run with `nix develop -c lake env lean docs/process/proof-transforms/scratch/Probe.lean`.
No output expected.
-/

namespace Linear.Simplex
set_option autoImplicit false
open Std

/-! `omega` does not see through `Var := Nat`: a goal or hypothesis whose type
is written with `Var` is not a constraint to it. `grind` closes such goals, and
so does `omega` after `unfold Var at *`. -/

example (w nf : Var) (h : w < nf) : w ≠ nf + 1 := by
  fail_if_success omega
  grind
example (w nf : Var) (h : w < nf) : w ≠ nf + 1 := by unfold Var at *; omega
example (P : Var → Prop) (nf : Var) (hlt : ∀ w, P w → w < nf) (h : P (nf + 1)) : False := by
  have := hlt _ h
  fail_if_success omega
  grind

/-! `preprocess` and `generateTransform` unfold by `rfl`, pairs included. -/

example (allVars : TreeSet Var) (objs : List ObjectiveFunction) (dm : VarDomainMap)
    (cs : List PolyConstraint) :
    preprocess allVars objs dm cs
      = (objs.map (fun obj =>
            (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
              ([], allVars.max?.getD 0 + 1)).1.foldr applyTransformToObjective obj),
          (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
              ([], allVars.max?.getD 0 + 1)).1.foldr applyTransformToConstraints cs,
          (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
              ([], allVars.max?.getD 0 + 1)).1) := rfl

example (dm : TreeMap Var VarDomain) (v : Var) (p : List VarTransform × Var) :
    generateTransform dm v p
      = ((getTransform p.2 v (dm.getD v unbounded)).1 ++ p.1,
          p.2 + (getTransform p.2 v (dm.getD v unbounded)).2) := rfl

end Linear.Simplex
