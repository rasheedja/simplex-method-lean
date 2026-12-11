import Lean
import Linear

/-! # Reviewer's dump (implementation review, point 2, kernel level)

For each of the 50 names of the scratch: its kind, its type as the kernel has it, and for a
definition its value, each printed with `repr` (the full term: binder names, binder kinds,
universe levels, every constant by its full name). For a definition, also every auxiliary
constant its value uses whose name extends the definition's (matchers and the like), so that
the comparison is of the whole definition.

One thing is normalised: the name of a binder the user did not write (`fun _ => …`, a
pattern variable). Lean gives such a binder a generated name that contains the name of the
file being compiled, so it differs between the scratch file and a library module. Binder
names do not matter to the kernel; the names the user wrote are kept as they are. With that,
two dumps are equal exactly when the terms are. -/

section ReviewDump
open Lean Elab Command

def reviewDumpNames : List Name := [
  `Linear.Simplex.le_of_minKey?_filter_eq_some,
  `Linear.Simplex.le_of_coeff_pos_of_minKey?_filter_eq_some,
  `Linear.Simplex.not_mul_pos_of_pos_of_neg,
  `Linear.Simplex.neg_of_mul_pos_of_nonpos,
  `Linear.Simplex.exists_mul_pos_of_evalLinear_pos,
  `Linear.Simplex.Dict.direction,
  `Linear.Simplex.Dict.direction_of_getElem?_eq_some,
  `Linear.Simplex.Dict.direction_of_not_mem,
  `Linear.Simplex.Dict.extend_single_eq_add_mul,
  `Linear.Simplex.Dict.coeff_eq_evalLinear_direction,
  `Linear.Simplex.Dict.exists_mul_direction_pos,
  `Linear.Simplex.PivotStep,
  `Linear.Simplex.PivotStep.entering,
  `Linear.Simplex.PivotStep.leaving,
  `Linear.Simplex.PivotStep.mem_iff,
  `Linear.Simplex.PivotStep.leaving_mem,
  `Linear.Simplex.PivotStep.entering_not_mem,
  `Linear.Simplex.PivotStep.entering_mem,
  `Linear.Simplex.PivotStep.leaving_not_mem,
  `Linear.Simplex.PivotStep.feasible,
  `Linear.Simplex.PivotStep.sat_iff,
  `Linear.Simplex.PivotStep.constants,
  `Linear.Simplex.PivotStep.objective_le,
  `Linear.Simplex.PivotStep.extend_zero_eq,
  `Linear.Simplex.IsRun,
  `Linear.Simplex.IsRun.feasible,
  `Linear.Simplex.IsRun.sat_iff,
  `Linear.Simplex.IsRun.objective_le,
  `Linear.Simplex.IsRun.mem_of_mem,
  `Linear.Simplex.IsRun.not_mem_of_not_mem,
  `Linear.Simplex.IsRun.shift,
  `Linear.Simplex.exists_max_lt,
  `Linear.Simplex.IsRun.basis_ne,
  `Linear.Simplex.IsRun.basis_ne_of_lt,
  `Linear.Simplex.Dict.VarsBelow,
  `Linear.Simplex.exists_bound_of_list,
  `Linear.Simplex.Dict.exists_varsBelow,
  `Linear.Simplex.Dict.VarsBelow.lt_of_mem,
  `Linear.Simplex.pivot_varsBelow,
  `Linear.Simplex.IsRun.varsBelow,
  `Linear.Simplex.basisCode,
  `Linear.Simplex.basisCode_lt,
  `Linear.Simplex.mem_iff_of_basisCode_eq,
  `Linear.Simplex.not_injective_of_lt,
  `Linear.Simplex.IsRun.length_lt,
  `Linear.Simplex.seqCons,
  `Linear.Simplex.pivot_ne_outOfFuel,
  `Linear.Simplex.exists_isRun_of_outOfFuel,
  `Linear.Simplex.simplexPivot_terminates_of_varsBelow,
  `Linear.Simplex.simplexPivot_terminates
]

/-- Replace every generated binder name by one fixed name. -/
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

elab "#review_dump" : command => do
  let env ← getEnv
  let mut out := ""
  for n in reviewDumpNames do
    let some ci := env.find? n | out := out ++ s!"MISSING {n}\n"
    out := out ++ s!"== {n} : {reviewKind ci}\ntype: {repr (reviewCleanBinders ci.type)}\n"
    if let .defnInfo d := ci then
      out := out ++ s!"value: {repr (reviewCleanBinders d.value)}\n"
      -- auxiliary constants of this definition, transitively
      let mut seen : NameSet := {}
      let mut stack := d.value.getUsedConstants
      let mut aux : Array Name := #[]
      while !stack.isEmpty do
        let m := stack.back!
        stack := stack.pop
        if seen.contains m then continue
        seen := seen.insert m
        if n.isPrefixOf m && m != n then
          aux := aux.push m
          if let some ci' := env.find? m then
            stack := stack ++ ci'.type.getUsedConstants
            if let some v := ci'.value? then stack := stack ++ v.getUsedConstants
      for m in aux.qsort (fun a b => a.toString < b.toString) do
        let some ci' := env.find? m | continue
        out := out ++ s!"-- aux {m} : {reviewKind ci'}\ntype: {repr (reviewCleanBinders ci'.type)}\n"
        if let some v := ci'.value? then out := out ++ s!"value: {repr (reviewCleanBinders v)}\n"
  IO.println out

end ReviewDump

#review_dump
