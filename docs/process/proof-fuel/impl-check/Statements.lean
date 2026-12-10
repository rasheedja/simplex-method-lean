import Lean
import Linear

/-!
Every statement of `plan.md` (Revision 2) and of `plan-review-round1.md`,
restated here as the plan and the review write it and closed with the library
theorem of the same name. The library differs from those texts only in which
arguments are implicit and in universe generality; this file checks that each
written statement still follows in one step.

The `Fuel` statements of item 1 are in the form of `scratch/PlanReview.lean`
(explicit `fuel fuel'`), item 2 and item 5 in the form of the plan's sentence.

    nix develop -c lake env lean docs/process/proof-fuel/impl-check/Statements.lean

The expected result is exit 0 and the two lines the last command prints.
-/

set_option autoImplicit false

open Linear.Simplex Std

namespace FuelStatements

universe u v

/-! ## `ExceptLemmas`: review point 6, with its universes -/

section ExceptLemmas

variable {ε : Type u} {α β : Type v}

example (a : α) : (pure a : Except ε α) = .ok a := pure_eq a
example (e : ε) : (throw e : Except ε α) = .error e := throw_eq e
example (a : α) (f : α → Except ε β) : ((.ok a : Except ε α) >>= f) = f a := ok_bind a f
example (e : ε) (f : α → Except ε β) : ((.error e : Except ε α) >>= f) = .error e :=
  error_bind e f
example {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := bind_eq_ok
example {x : Except ε α} {f : α → Except ε β} {e : ε} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := bind_eq_error
example {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := pure_eq_ok
example {e : ε} {b : α} : (throw e : Except ε α) ≠ .ok b := throw_ne_ok
example {a : α} {e : ε} : (pure a : Except ε α) ≠ .error e := pure_ne_error
example {e e' : ε} : (throw e : Except ε α) = .error e' ↔ e = e' := throw_eq_error
example {x : Except ε α} {b : α} : x.toOption = some b ↔ x = .ok b := toOption_eq_some
example {f : β → α → Except ε β} {b r : β} :
    ([] : List α).foldlM f b = .ok r ↔ b = r := foldlM_nil_eq_ok
example {f : β → α → Except ε β} {b r : β} {x : α} {xs : List α} :
    (x :: xs).foldlM f b = .ok r ↔ ∃ b', f b x = .ok b' ∧ xs.foldlM f b' = .ok r :=
  foldlM_cons_eq_ok

example {f : α → Except ε β} {ys : List β} :
    ([] : List α).mapM f = .ok ys ↔ ys = [] := mapM_nil_eq_ok
example {f : α → Except ε β} {x : α} {xs : List α} {ys : List β} :
    (x :: xs).mapM f = .ok ys ↔ ∃ y ys', f x = .ok y ∧ xs.mapM f = .ok ys' ∧ ys = y :: ys' :=
  mapM_cons_eq_ok
example {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := length_of_mapM_eq_ok h
example {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    f xs[i] = .ok ys[i] := getElem_of_mapM_eq_ok h i hx hy
example {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = .ok y :=
  exists_of_mem_of_mapM_eq_ok h hy
example {δ : Type v} {f : α → Except ε β} {g : β → δ} {g' : α → δ}
    (hfg : ∀ x y, f x = .ok y → g y = g' x) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.map g = xs.map g' := map_of_mapM_eq_ok hfg h
example {f : α → Except ε β} {xs : List α}
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := mapM_eq_ok_of_forall h
example {f : α → Except ε β} {xs : List α} {e : ε}
    (h : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e := exists_of_mapM_eq_error h

example {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b r : β}
    (h : xs.foldlM f b = .ok r) (h0 : P b)
    (hstep : ∀ b x b', x ∈ xs → P b → f b x = .ok b' → P b') : P r :=
  foldlM_eq_ok_induction P h h0 hstep
example {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b : β}
    (h0 : P b) (hstep : ∀ b x, x ∈ xs → P b → ∃ b', f b x = .ok b' ∧ P b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r := foldlM_eq_ok_of_forall P h0 hstep

example {σ : Type v} {f : σ → α → Except ε (σ × β)} (P : σ → Prop)
    {xs : List α} {s : σ} (h0 : P s)
    (hstep : ∀ s x, x ∈ xs → P s → ∃ s' y, f s x = .ok (s', y) ∧ P s') :
    ∃ s' ys, mapAccumLM f s xs = .ok (s', ys) ∧ P s' := mapAccumLM_eq_ok_of_forall P h0 hstep

example {x : Except ε α} : x.toOption = none ↔ ∃ e, x = .error e := toOption_eq_none
example (x : Except ε α) : (∃ a, x = .ok a) ∨ ∃ e, x = .error e := eq_ok_or_eq_error x

end ExceptLemmas

/-! ## `Fuel`: `Refines` (the plan, and review point 3) -/

example {α : Type} (a b : Except SolverError α) :
    Refines a b = (a = b ∨ a = .error .outOfFuel) := rfl

example {α : Type} (a : Except SolverError α) : Refines a a := Refines.refl a
example {α β : Type} {a b : Except SolverError α} {k k' : α → Except SolverError β}
    (hab : Refines a b) (hk : ∀ x, Refines (k x) (k' x)) : Refines (a >>= k) (b >>= k') :=
  Refines.bind hab hk
example {α β : Type} {g g' : α → Except SolverError β} (h : ∀ x, Refines (g x) (g' x))
    (l : List α) : Refines (l.mapM g) (l.mapM g') := mapM_refines h l
example {α : Type} {a b : Except SolverError α} (h : Refines a b) {r : α}
    (ha : a = .ok r) : b = .ok r := h.eq_ok ha
example {α : Type} {a b : Except SolverError α} (h : Refines a b)
    {m : String} (ha : a = .error (.impossible m)) : b = .error (.impossible m) :=
  h.eq_impossible ha
example {α : Type} {a b : Except SolverError α} (h : Refines a b)
    (hb : b = .error .outOfFuel) : a = .error .outOfFuel := h.eq_outOfFuel hb

/-! ## Item 1: each fueled function at `fuel` is refined by itself at `fuel'` -/

example (objectiveVar : Var) :
    ∀ (fuel fuel' : Nat) (dictionary : Dict), fuel ≤ fuel' →
      Refines (simplexPivot fuel objectiveVar dictionary)
        (simplexPivot fuel' objectiveVar dictionary) :=
  fun _ _ dictionary hle => simplexPivot_refines hle objectiveVar dictionary

example (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (reservedVars : Std.TreeSet Var) (system : List PolyConstraint) :
    Refines (runPhaseOne fuel reservedVars system) (runPhaseOne fuel' reservedVars system) :=
  runPhaseOne_refines hle reservedVars system

example (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (reservedVars : Std.TreeSet Var) (system : List PolyConstraint) :
    Refines (findFeasibleSolutionReserving fuel reservedVars system)
      (findFeasibleSolutionReserving fuel' reservedVars system) :=
  findFeasibleSolutionReserving_refines hle reservedVars system

example (fuel fuel' : Nat) (hle : fuel ≤ fuel') (system : List PolyConstraint) :
    Refines (findFeasibleSolution fuel system) (findFeasibleSolution fuel' system) :=
  findFeasibleSolution_refines hle system

example (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (objFunction : ObjectiveFunction) (feasibleSystem : FeasibleSystem) :
    Refines (optimizeFeasibleSystem fuel objFunction feasibleSystem)
      (optimizeFeasibleSystem fuel' objFunction feasibleSystem) :=
  optimizeFeasibleSystem_refines hle objFunction feasibleSystem

example (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (originalVars : Std.TreeSet Var) (transforms : List VarTransform)
    (feasibleSystem : FeasibleSystem) (pair : ObjectiveFunction × ObjectiveFunction) :
    Refines (optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair)
      (optimizeAllObjectives.optimizeOne fuel' originalVars transforms feasibleSystem pair) :=
  optimizeOne_refines hle originalVars transforms feasibleSystem pair

example (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (originalVars : Std.TreeSet Var) (transforms : List VarTransform)
    (feasibleSystem : FeasibleSystem) (objPairs : List (ObjectiveFunction × ObjectiveFunction)) :
    Refines (optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs)
      (optimizeAllObjectives fuel' originalVars transforms feasibleSystem objPairs) :=
  optimizeAllObjectives_refines hle originalVars transforms feasibleSystem objPairs

example (fuel fuel' : Nat) (hle : fuel ≤ fuel') (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    Refines (twoPhaseSimplex fuel domainMap objs constraints)
      (twoPhaseSimplex fuel' domainMap objs constraints) :=
  twoPhaseSimplex_refines hle domainMap objs constraints

/-! ## Item 2: `f fuel args = .ok r → f fuel' args = .ok r`, for `fuel ≤ fuel'` -/

section Item2

variable (fuel fuel' : Nat) (hle : fuel ≤ fuel')
include hle

example (v : Var) (d : Dict) (r : Option Dict) :
    simplexPivot fuel v d = .ok r → simplexPivot fuel' v d = .ok r :=
  simplexPivot_eq_ok_of_le hle

example (reservedVars : TreeSet Var) (system : List PolyConstraint) (r : Option FeasibleSystem) :
    runPhaseOne fuel reservedVars system = .ok r → runPhaseOne fuel' reservedVars system = .ok r :=
  runPhaseOne_eq_ok_of_le hle

example (reservedVars : TreeSet Var) (system : List PolyConstraint) (r : Option FeasibleSystem) :
    findFeasibleSolutionReserving fuel reservedVars system = .ok r →
      findFeasibleSolutionReserving fuel' reservedVars system = .ok r :=
  findFeasibleSolutionReserving_eq_ok_of_le hle

example (system : List PolyConstraint) (r : Option FeasibleSystem) :
    findFeasibleSolution fuel system = .ok r → findFeasibleSolution fuel' system = .ok r :=
  findFeasibleSolution_eq_ok_of_le hle

example (objFunction : ObjectiveFunction) (feasibleSystem : FeasibleSystem)
    (r : OptimisationOutcome) :
    optimizeFeasibleSystem fuel objFunction feasibleSystem = .ok r →
      optimizeFeasibleSystem fuel' objFunction feasibleSystem = .ok r :=
  optimizeFeasibleSystem_eq_ok_of_le hle

example (originalVars : TreeSet Var) (transforms : List VarTransform)
    (feasibleSystem : FeasibleSystem) (pair : ObjectiveFunction × ObjectiveFunction)
    (r : ObjectiveResult) :
    optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair = .ok r →
      optimizeAllObjectives.optimizeOne fuel' originalVars transforms feasibleSystem pair
        = .ok r :=
  optimizeOne_eq_ok_of_le hle

example (originalVars : TreeSet Var) (transforms : List VarTransform)
    (feasibleSystem : FeasibleSystem) (objPairs : List (ObjectiveFunction × ObjectiveFunction))
    (r : List ObjectiveResult) :
    optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs = .ok r →
      optimizeAllObjectives fuel' originalVars transforms feasibleSystem objPairs = .ok r :=
  optimizeAllObjectives_eq_ok_of_le hle

example (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) (r : SimplexResult) :
    twoPhaseSimplex fuel domainMap objs constraints = .ok r →
      twoPhaseSimplex fuel' domainMap objs constraints = .ok r :=
  twoPhaseSimplex_eq_ok_of_le hle

/-- The `impossible` form, for `twoPhaseSimplex` only (`Port.lean`'s statement). -/
example (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) (message : String)
    (h : twoPhaseSimplex fuel domainMap objs constraints = .error (.impossible message)) :
    twoPhaseSimplex fuel' domainMap objs constraints = .error (.impossible message) :=
  impossible_persists hle h

end Item2

/-! ## Items 3, 4, 5 and review point 5 -/

example (fuel : Nat) (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) (result : SimplexResult) :
    solve fuel domainMap objs constraints = some result ↔
      twoPhaseSimplex fuel domainMap objs constraints = .ok result := solve_eq_some_iff

example : FuelMonotone solve := solve_fuelMonotone

example : Terminates solve → ∀ fuel dm objs cs e,
    twoPhaseSimplex fuel dm objs cs = .error e → e = .outOfFuel :=
  fun h _ _ _ _ _ he => only_error_is_outOfFuel h he

example {fuel fuel' : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {r r' : SimplexResult}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .ok r)
    (h' : twoPhaseSimplex fuel' domainMap objs constraints = .ok r') : r = r' :=
  twoPhaseSimplex_ok_unique h h'

/-! ## Item 6: review point 7, word for word -/

example (v : Var) (d : Dict) : simplexPivot 0 v d = .error .outOfFuel := simplexPivot_zero v d

example (fuel : Nat) (v : Var) (d : Dict) :
    simplexPivot (fuel + 1) v d =
      match d[v]? with
      | none => .error (.impossible "simplexPivot: objective row missing from the dictionary")
      | some objectiveRow =>
        match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? with
        | none => .ok (some d)
        | some pivotNonBasicVar =>
          match simplexPivot.ratioTest v d pivotNonBasicVar with
          | none => .ok none
          | some pivotBasicVar =>
            pivot pivotBasicVar pivotNonBasicVar d >>= simplexPivot fuel v :=
  simplexPivot_succ fuel v d

example {fuel : Nat} {v : Var} {d : Dict} (h : d[v]? = none) :
    simplexPivot (fuel + 1) v d
      = .error (.impossible "simplexPivot: objective row missing from the dictionary") :=
  simplexPivot_succ_of_missing h

example {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    (h : d[v]? = some row)
    (hopt : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) :
    simplexPivot (fuel + 1) v d = .ok (some d) := simplexPivot_succ_of_optimal h hopt

example {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = none) :
    simplexPivot (fuel + 1) v d = .ok none := simplexPivot_succ_of_unbounded h he hr

example {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e l : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = some l) :
    simplexPivot (fuel + 1) v d = pivot l e d >>= simplexPivot fuel v :=
  simplexPivot_succ_of_pivot h he hr

end FuelStatements

/-! ## Which lemmas are `simp`

Revision 2 item 6: the four that decide `pure`/`throw` against `.ok`/`.error`
are `@[simp]`, and `pure_eq` and `throw_eq` are not. This also checks that no
other declaration of the two new modules is. -/

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let simpTheorems ← getSimpTheorems
  let expected := [``pure_eq_ok, ``throw_ne_ok, ``pure_ne_error, ``throw_eq_error]
  let modules := [`Linear.Simplex.Proofs.ExceptLemmas, `Linear.Simplex.Proofs.Fuel]
  let mut found : Array Name := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[idx.toNat]! do continue
    if simpTheorems.isLemma (.decl name) then found := found.push name
  let sorted := found.qsort Name.lt
  IO.println s!"simp lemmas of the two new modules: {sorted}"
  unless sorted.toList == (expected.toArray.qsort Name.lt).toList do
    throwError "expected exactly {expected}"
  unless simpTheorems.isLemma (.decl ``mapAccumLM_nil) do
    throwError "the check does not see simp lemmas"
  if simpTheorems.isLemma (.decl ``mapAccumLM_eq_ok_of_forall) then
    throwError "mapAccumLM_eq_ok_of_forall is simp"
  IO.println "as expected: the four pure/throw lemmas, and nothing else"
