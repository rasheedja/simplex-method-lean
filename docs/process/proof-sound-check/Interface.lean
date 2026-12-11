import Linear

/-!
Plan review of `proof/sound`, round 1, point 1 (reviewer's scratch; not library code).

Every phase-one name that the `proof/sound` scratch takes from its prelude and not from a
committed file of its own base, stated here in the prelude's form (`scratch/All.lean` of the
`lean-sound` worktree; the list is the output of `#review_interface` in
`docs/process/proof-sound/review-scratch/Check.out` there) and closed by the library's
declaration of the same name. If the library stated one of them differently, its `example`
would not compile. Against `import Linear` at phase-one commit 969ac82.

    nix develop -c lake env lean docs/process/proof-sound-check/Interface.lean

Expected: no output.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The two definitions -/

example (cs : List PolyConstraint) (y : Assignment) :
    NonnegSolution cs y = ((∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y) := rfl

/-- `Represents` has the seven fields of the prelude's structure, with the prelude's types, and
nothing else: it is built here from exactly those seven. -/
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
  ⟨feasible, coeff_objective_eq_zero, fresh, artificial_not_mem, artificial_not_key, extend,
    restrict⟩

section Fields

variable {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}

/-! ## The five fields the scratch reads -/

example (h : fs.Represents reserved cs) : Dict.Feasible fs.objectiveVar fs.dict := h.feasible

example (h : fs.Represents reserved cs) : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    coeff row.varMapSum fs.objectiveVar = 0 := h.coeff_objective_eq_zero

example (h : fs.Represents reserved cs) : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar := h.fresh

example (h : fs.Represents reserved cs) : ∀ y, NonnegSolution cs y →
    ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
      ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v := h.extend

example (h : fs.Represents reserved cs) :
    ∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
      ∀ c ∈ cs, c.Holds x := h.restrict

/-! ## The six lemmas -/

example (h : fs.Represents reserved cs) : ∃ y, NonnegSolution cs y := h.exists_nonnegSolution

example (d : Dict) (v : Var) (row : DictValue) (x : Assignment) :
    Dict.Sat (d.insert v row) x ↔ x v = row.value x ∧ Dict.Sat (d.erase v) x :=
  Dict.sat_insert_iff d v row x

example (d : Dict) (v : Var) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔
      ∀ (w : Var) (r : DictValue), d[w]? = some r → w ≠ v → x w = r.value x :=
  Dict.sat_erase_iff d v x

example (row : DictValue) (x : Assignment) (w : Var) (a : SimplexNum)
    (h : coeff row.varMapSum w = 0) :
    row.value (fun v => if v = w then a else x v) = row.value x :=
  DictValue.value_update_of_coeff_eq_zero row x w a h

example {d : Dict} {z : Var} {row : DictValue} (hf : d.Feasible z)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum z = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum z = 0) :
    Dict.Feasible z (d.insert z row) :=
  hf.insert_objective hrow hself hold

example {arts : List Var} {a : Var} : a ∈ (TreeSet.ofList arts : TreeSet Var) ↔ a ∈ arts :=
  mem_ofList_iff

/-! ## The four theorems of `Proofs/PhaseOne.lean`, in the forms of the plan -/

variable {fuel : Nat}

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

end Fields

end Linear.Simplex
