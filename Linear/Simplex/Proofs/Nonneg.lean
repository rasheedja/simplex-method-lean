import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.LinearExpr

/-!
# The non-negative problem

`twoPhaseSimplex` does not solve the caller's problem. `preprocess` rewrites
it into a problem in which every variable is non-negative, the two phases
solve that, and `postprocess` maps the answer back. This file says what
"feasible", "optimal" and "unbounded" mean for the rewritten problem, and
proves how those three notions meet the specification on one side and the
statements of the phases on the other. `Proofs/Preprocess.lean` carries a
statement in these terms back to the caller's problem.

## The definitions

* `FeasibleNonneg objs cs y`: every constraint of `cs` holds at `y`, and `y`
  is `≥ 0` at every variable that `objs` or `cs` mention.
* `IsOptimalNonneg objs cs obj y`: `y` is such a point and no such point is
  better for `obj`.
* `IsUnboundedNonneg objs cs obj`: such points reach every value of `obj`.

They are the hypotheses of the transport theorems of `Proofs/Preprocess.lean`
(`feasible_decode`, `isOptimal_decode`, `isUnbounded_of_preprocess`, ...), so
they are what the final assembly has to establish about the phases.

## Design decisions

* **`FeasibleNonneg` is `Feasible` with every mentioned domain `nonNegative`**
  (`feasible_iff_feasibleNonneg`, and the same for the other two). So the
  three definitions add nothing to what a reader of `Spec.lean` has to trust:
  the rewritten problem is an instance of the specification's own notions.
* **Non-negative on the mentioned variables, not everywhere.** `Feasible` asks
  for the domain of a variable only where the problem mentions it, and
  `FeasibleNonneg` does the same. The phases state their results in the other
  form, "non-negative at every variable", which is what a dictionary argument
  gives. The two forms are not the same statement, and neither can replace
  the other:
  - the map phase two reports also holds the objective variable, whose value
    is the objective value and may be negative, so the reported point is not
    non-negative everywhere;
  - a point that is feasible in the sense of the specification says nothing
    about the variables the problem does not mention.

  The lemmas of the last section carry one form to the other, in both
  directions. The assembly uses them; the phases need this file for
  `mem_collectAllVars` at most.
* **The objective list is a parameter.** `Mentions` looks at all objectives of
  the call, so the rewritten problem is the pair of all rewritten objectives
  and the rewritten constraints, for each objective that is optimised. With a
  variable that only an objective mentions, say `max -x` with `x ≥ 0` and no
  constraint on `x`, the answer 0 is optimal only against competitors that
  are non-negative at `x`.

## Contents

* The three definitions.
* `mem_collectAllVars`: `collectAllVars` collects exactly the mentioned
  variables. The phases use it with no objectives, `collectAllVars [] cs`.
* A problem looks at an assignment only on the mentioned variables:
  `value_congr_of_mentions`, `feasible_congr`, `isOptimal_congr`,
  `FeasibleNonneg.congr`.
* The three definitions against the specification:
  `feasible_iff_feasibleNonneg`, `isOptimal_iff_isOptimalNonneg`,
  `isUnbounded_iff_isUnboundedNonneg`.
* The bridge to "non-negative at every variable": `feasibleNonneg_of_nonneg`,
  `feasibleNonneg_of_nonneg_of_ne`, `FeasibleNonneg.exists_nonneg`,
  `not_feasibleNonneg_of_forall_nonneg`, `isOptimalNonneg_of_forall_nonneg`,
  `isUnboundedNonneg_of_forall_exists_nonneg`, and `FeasibleNonneg.of_objs`.

## Conventions

* No lemma of this file is `@[simp]`: each is used by name.
* An argument that a hypothesis determines is implicit. The hypothesis
  `hagree` of a congruence lemma comes first, as the argument a caller has to
  write out.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The definitions -/

/-- `y` is a feasible point of a problem in which every variable is
non-negative: every constraint holds and every mentioned variable is `≥ 0`. -/
def FeasibleNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (y : Assignment) : Prop :=
  (∀ c ∈ constraints, c.Holds y) ∧ ∀ var, Mentions objs constraints var → 0 ≤ y var

/-- `IsOptimal` for a problem in which every variable is non-negative. -/
def IsOptimalNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) (y : Assignment) : Prop :=
  FeasibleNonneg objs constraints y ∧
    ∀ y', FeasibleNonneg objs constraints y' → obj.NoWorse y y'

/-- `IsUnbounded` for a problem in which every variable is non-negative. -/
def IsUnboundedNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) : Prop :=
  ∀ bound, ∃ y, FeasibleNonneg objs constraints y ∧ obj.Beats y bound

/-! ## `collectAllVars` and `Mentions` -/

/-- `collectAllVars` collects exactly the mentioned variables. This is the one
place where the set the solver computes and the predicate of the specification
are identified; `preprocess` and `postprocess` take the set, every statement
takes the predicate. -/
theorem mem_collectAllVars (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v : Var) :
    v ∈ collectAllVars objs cs ↔ Mentions objs cs v := by
  simp only [collectAllVars, mem_unions_append, mem_unions_map, mem_keysSet, Mentions]

/-! ## A problem looks at an assignment on the mentioned variables only

Two assignments that agree on the mentioned variables are the same point to
every objective of the list, to `Feasible`, to `IsOptimal` and to
`FeasibleNonneg`. This is what makes a statement "on the mentioned variables"
enough: `postprocess` returns a map that agrees with the decoded point only
there. -/

section Congr

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}

/-- An objective of the list has the same value at two assignments that agree
on the mentioned variables. -/
theorem value_congr_of_mentions {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) : obj.value x = obj.value x' :=
  evalLinear_congr_of_mem _ x x' (fun var hvar => hagree var (Or.inl ⟨obj, hobj, hvar⟩))

/-- `Feasible` passes to an assignment that agrees on the mentioned variables. -/
theorem feasible_congr {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) (hx : Feasible dm objs cs x) :
    Feasible dm objs cs x' :=
  ⟨fun c hc => (holds_congr c x x' (fun var hvar => hagree var (Or.inr ⟨c, hc, hvar⟩))).mp
      (hx.1 c hc),
    fun var hvar => hagree var hvar ▸ hx.2 var hvar⟩

/-- `IsOptimal`, for an objective of the list, passes to an assignment that
agrees on the mentioned variables. The objective has to be in the list: one
outside it may read a variable on which the two assignments differ. -/
theorem isOptimal_congr {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) (hx : IsOptimal dm objs cs obj x) : IsOptimal dm objs cs obj x' := by
  refine ⟨feasible_congr hagree hx.1, fun y hy => ?_⟩
  have h := hx.2 y hy
  rw [noWorse_iff] at h ⊢
  rw [← value_congr_of_mentions hagree hobj]
  exact h

/-- `FeasibleNonneg` passes to an assignment that agrees on the mentioned
variables. -/
theorem FeasibleNonneg.congr {y y' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → y var = y' var) (hy : FeasibleNonneg objs cs y) :
    FeasibleNonneg objs cs y' :=
  ⟨fun c hc => (holds_congr c y y' (fun var hvar => hagree var (Or.inr ⟨c, hc, hvar⟩))).mp
      (hy.1 c hc),
    fun var hvar => hagree var hvar ▸ hy.2 var hvar⟩

end Congr

/-! ## The three definitions against the specification

For a domain map that gives every mentioned variable the domain `nonNegative`,
the three definitions are `Feasible`, `IsOptimal` and `IsUnbounded`. Nothing
later uses these lemmas: they are the check that the definitions say what is
meant. -/

section Spec

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}

/-- `FeasibleNonneg` is `Feasible` for a domain map that makes every mentioned
variable `nonNegative`. -/
theorem feasible_iff_feasibleNonneg
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (y : Assignment) :
    Feasible dm objs cs y ↔ FeasibleNonneg objs cs y :=
  and_congr Iff.rfl (forall_congr' fun var => forall_congr' fun hvar => by
    rw [h var hvar]
    exact SpecSanity.contains_nonNegative _)

/-- `IsOptimalNonneg` is `IsOptimal` for such a domain map. -/
theorem isOptimal_iff_isOptimalNonneg
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction)
    (y : Assignment) : IsOptimal dm objs cs obj y ↔ IsOptimalNonneg objs cs obj y :=
  and_congr (feasible_iff_feasibleNonneg h y)
    (forall_congr' fun y' => imp_congr (feasible_iff_feasibleNonneg h y') Iff.rfl)

/-- `IsUnboundedNonneg` is `IsUnbounded` for such a domain map. -/
theorem isUnbounded_iff_isUnboundedNonneg
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction) :
    IsUnbounded dm objs cs obj ↔ IsUnboundedNonneg objs cs obj :=
  forall_congr' fun _ => exists_congr fun y => and_congr (feasible_iff_feasibleNonneg h y) Iff.rfl

end Spec

/-! ## The bridge to "non-negative at every variable"

The phases prove their results about assignments that are non-negative at
every variable, with one exception: the map phase two reports also holds the
objective variable. The lemmas of this section go between that form and the
three definitions.

* A solution that is `≥ 0` everywhere is a `FeasibleNonneg` point:
  `feasibleNonneg_of_nonneg`.
* The reported point, `≥ 0` except at the objective variable, is a
  `FeasibleNonneg` point: `feasibleNonneg_of_nonneg_of_ne`.
* If no solution is `≥ 0` everywhere, there is no `FeasibleNonneg` point:
  `not_feasibleNonneg_of_forall_nonneg`.
* A point that is no worse than every solution that is `≥ 0` everywhere is
  `IsOptimalNonneg`: `isOptimalNonneg_of_forall_nonneg`.
* If solutions that are `≥ 0` everywhere beat every bound, the problem is
  `IsUnboundedNonneg`: `isUnboundedNonneg_of_forall_exists_nonneg`.
-/

section Bridge

variable {objs : List ObjectiveFunction} {cs : List PolyConstraint} {y : Assignment}

/-- From "everywhere" to "on the mentioned variables": an assignment that is
non-negative at every variable and satisfies the constraints is feasible,
whatever the objectives. For the witnesses the phases produce. -/
theorem feasibleNonneg_of_nonneg (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, 0 ≤ y var) :
    FeasibleNonneg objs cs y :=
  ⟨hcs, fun var _ => h0 var⟩

/-- From "everywhere but `z`" to "on the mentioned variables": the map a phase
reports also holds the objective variable `z`, whose value may be negative and
which the problem does not mention. -/
theorem feasibleNonneg_of_nonneg_of_ne {z : Var} (hz : ¬ Mentions objs cs z)
    (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var) : FeasibleNonneg objs cs y :=
  ⟨hcs, fun var hvar => h0 var (fun e => hz (e ▸ hvar))⟩

/-- Fewer objectives, fewer variables that have to be non-negative: a feasible
point stays feasible when the objectives are dropped. Phase one knows no
objectives; this reads a point of the full problem as a point of the problem
phase one sees. -/
theorem FeasibleNonneg.of_objs (h : FeasibleNonneg objs cs y) : FeasibleNonneg [] cs y :=
  ⟨h.1, fun var hvar => h.2 var (hvar.elim (fun ⟨_, ho, _⟩ => nomatch ho) Or.inr)⟩

/-- From "on the mentioned variables" to "everywhere": set the point to 0 off
the mentioned variables. The result is non-negative at every variable, still
satisfies the constraints, and agrees with `y` wherever the problem looks. For
a point that has to be handed to a statement of the phases: a competitor in
"optimal", the point in "infeasible". -/
theorem FeasibleNonneg.exists_nonneg (h : FeasibleNonneg objs cs y) :
    ∃ y', (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var := by
  classical
  refine ⟨fun var => if Mentions objs cs var then y var else 0, fun var => ?_, fun c hc => ?_,
    fun var hvar => ite_eq_left hvar⟩
  · show 0 ≤ if Mentions objs cs var then y var else 0
    by_cases hvar : Mentions objs cs var
    · rw [ite_eq_left hvar]
      exact h.2 var hvar
    · rw [ite_eq_right hvar]
      exact Rat.le_refl
  · exact (holds_congr c y _
      (fun var hvar => (ite_eq_left (Or.inr ⟨c, hc, hvar⟩)).symm)).mp (h.1 c hc)

/-- Infeasible: if no assignment that is non-negative at every variable
satisfies the constraints, there is no `FeasibleNonneg` point, whatever the
objectives. -/
theorem not_feasibleNonneg_of_forall_nonneg
    (h : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → ¬ ∀ c ∈ cs, c.Holds y') :
    ¬ FeasibleNonneg objs cs y := fun hy =>
  let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
  h y' h0 hcs

/-- Optimal: it is enough to be no worse than the competitors that are
non-negative at every variable, which is what a dictionary argument gives. The
objective has to be in the list: one outside it may read a variable that
`FeasibleNonneg.exists_nonneg` sets to 0. -/
theorem isOptimalNonneg_of_forall_nonneg {obj : ObjectiveFunction} (hobj : obj ∈ objs)
    (hy : FeasibleNonneg objs cs y)
    (hbest : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → (∀ c ∈ cs, c.Holds y') → obj.NoWorse y y') :
    IsOptimalNonneg objs cs obj y := by
  refine ⟨hy, fun y'' hy'' => ?_⟩
  obtain ⟨y', h0, hcs, hagree⟩ := hy''.exists_nonneg
  have h := hbest y' h0 hcs
  rw [noWorse_iff] at h ⊢
  rw [← value_congr_of_mentions hagree hobj]
  exact h

/-- Unbounded: witnesses that are non-negative at every variable will do. -/
theorem isUnboundedNonneg_of_forall_exists_nonneg {obj : ObjectiveFunction}
    (h : ∀ bound, ∃ y : Assignment,
      (∀ var, 0 ≤ y var) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound) :
    IsUnboundedNonneg objs cs obj := fun bound =>
  let ⟨y, h0, hcs, hbeat⟩ := h bound
  ⟨y, feasibleNonneg_of_nonneg hcs h0, hbeat⟩

end Bridge

end Linear.Simplex
