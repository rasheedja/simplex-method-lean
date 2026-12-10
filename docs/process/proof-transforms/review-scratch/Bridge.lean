import Linear.Simplex.Proofs.LinearExpr
import Linear.Simplex.Solver.TwoPhase

/-!
# Plan review, point 1: how `FeasibleNonneg` meets "non-negative everywhere"

Run from the worktree root:

    nix develop -c lake env lean docs/process/proof-transforms/review-scratch/Bridge.lean

The plan's interface asks for `0 ≤ y var` on the mentioned variables. The
dictionary results of `proof/simplex-pivot` (`Dict.FeasiblePoint z d x`) and
the phase-one planner's `NonnegSolution cs y` ask for it at every variable
(other than the objective variable `z`). This file proves the lemmas that
carry one to the other, in the form proposed for `Proofs/Nonneg.lean`
(Part 1), and checks that phase theorems stated with "non-negative
everywhere" give the plan's `PhaseSpec` through them (Part 2).

Part 0 copies the plan's three definitions, `holds_congr` and `PhaseSpec`
from `scratch/Transforms.lean`, unchanged.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## Part 0: copied from the plan -/

def FeasibleNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (y : Assignment) : Prop :=
  (∀ c ∈ constraints, c.Holds y) ∧ ∀ var, Mentions objs constraints var → 0 ≤ y var

def IsOptimalNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) (y : Assignment) : Prop :=
  FeasibleNonneg objs constraints y ∧
    ∀ y', FeasibleNonneg objs constraints y' → obj.NoWorse y y'

def IsUnboundedNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) : Prop :=
  ∀ bound, ∃ y, FeasibleNonneg objs constraints y ∧ obj.Beats y bound

theorem holds_congr (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x ↔ c.Holds y :=
  ⟨SpecSanity.holds_congr c x y h, SpecSanity.holds_congr c y x (fun v hv => (h v hv).symm)⟩

structure PhaseSpec (Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop) : Prop where
  none : ∀ fuel reserved cs, findFeasibleSolutionReserving fuel reserved cs = .ok none →
    ∀ y, ¬ FeasibleNonneg [] cs y
  some : ∀ fuel reserved cs fs, findFeasibleSolutionReserving fuel reserved cs = .ok (some fs) →
    Good reserved cs fs
  feasible : ∀ reserved cs fs (objs : List ObjectiveFunction), Good reserved cs fs →
    (∀ o ∈ objs, ∀ v ∈ o.objective, v ∈ reserved) → ∃ y, FeasibleNonneg objs cs y
  optimal : ∀ fuel reserved cs fs (objs : List ObjectiveFunction) obj m, Good reserved cs fs →
    (∀ o ∈ objs, ∀ v ∈ o.objective, v ∈ reserved) → obj ∈ objs →
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) →
    IsOptimalNonneg objs cs obj (assignmentOf m)
  unbounded : ∀ fuel reserved cs fs (objs : List ObjectiveFunction) obj, Good reserved cs fs →
    (∀ o ∈ objs, ∀ v ∈ o.objective, v ∈ reserved) → obj ∈ objs →
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded →
    IsUnboundedNonneg objs cs obj

/-! ## Part 1: the bridge, as proposed for `Proofs/Nonneg.lean` -/

section Bridge

variable {objs : List ObjectiveFunction} {cs : List PolyConstraint} {y : Assignment}

/-- **From "on the mentioned variables" to "everywhere".** A feasible point can
be set to 0 off the mentioned variables: the result is non-negative at every
variable, satisfies the constraints and agrees with `y` where it matters. -/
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

/-- **From "everywhere but `z`" to "on the mentioned variables".** The point a
phase reports is non-negative at every variable other than the objective
variable `z`, which the problem does not mention. -/
theorem feasibleNonneg_of_nonneg_of_ne {z : Var} (hz : ¬ Mentions objs cs z)
    (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var) : FeasibleNonneg objs cs y :=
  ⟨hcs, fun var hvar => h0 var (fun e => hz (e ▸ hvar))⟩

/-- The plan's `feasibleNonneg_of_nonneg` is the case without `z`. -/
theorem feasibleNonneg_of_nonneg (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, 0 ≤ y var) :
    FeasibleNonneg objs cs y :=
  ⟨hcs, fun var _ => h0 var⟩

/-- The two readings have a feasible point together. -/
theorem exists_feasibleNonneg_iff :
    (∃ y, FeasibleNonneg objs cs y) ↔ ∃ y : Assignment, (∀ var, 0 ≤ y var) ∧ ∀ c ∈ cs, c.Holds y :=
  ⟨fun ⟨_, hy⟩ => let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg; ⟨y', h0, hcs⟩,
    fun ⟨y, h0, hcs⟩ => ⟨y, feasibleNonneg_of_nonneg hcs h0⟩⟩

/-- An objective of the list has the same value at two assignments that agree
on the mentioned variables, so the comparison does not change. -/
theorem noWorse_congr_right {obj : ObjectiveFunction} (hobj : obj ∈ objs) {x y y' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → y' var = y var) (h : obj.NoWorse x y') :
    obj.NoWorse x y := by
  have hval : obj.value y' = obj.value y :=
    evalLinear_congr_of_mem _ y' y (fun var hvar => hagree var (Or.inl ⟨obj, hobj, hvar⟩))
  cases obj <;> simp only [ObjectiveFunction.NoWorse] at h ⊢ <;> rw [← hval] <;> exact h

/-- **Optimal.** It is enough to beat the competitors that are non-negative at
every variable. This is what a dictionary argument gives. -/
theorem isOptimalNonneg_of_forall_nonneg {obj : ObjectiveFunction} (hobj : obj ∈ objs)
    (hy : FeasibleNonneg objs cs y)
    (hbest : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → (∀ c ∈ cs, c.Holds y') → obj.NoWorse y y') :
    IsOptimalNonneg objs cs obj y := by
  refine ⟨hy, fun y'' hy'' => ?_⟩
  obtain ⟨y', h0, hcs, hagree⟩ := hy''.exists_nonneg
  exact noWorse_congr_right hobj hagree (hbest y' h0 hcs)

/-- **Unbounded.** Witnesses that are non-negative at every variable will do. -/
theorem isUnboundedNonneg_of_forall_exists_nonneg {obj : ObjectiveFunction}
    (h : ∀ bound, ∃ y : Assignment, (∀ var, 0 ≤ y var) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound) :
    IsUnboundedNonneg objs cs obj := fun bound =>
  let ⟨y, h0, hcs, hbeat⟩ := h bound
  ⟨y, feasibleNonneg_of_nonneg hcs h0, hbeat⟩

end Bridge

/-! ## Part 2: phase theorems stated with "non-negative everywhere" give `PhaseSpec`

`PhaseShape` is what the dictionary results deliver without knowing
`FeasibleNonneg`: every point is non-negative at every variable, except that
the reported map also holds the objective variable. It speaks about one
objective at a time. `fresh` is the one fact about ids that is needed: the
objective variable is not a reserved id and not a key of a constraint. -/

structure PhaseShape (Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop) : Prop where
  none : ∀ fuel reserved cs, findFeasibleSolutionReserving fuel reserved cs = .ok none →
    ∀ y : Assignment, (∀ v, 0 ≤ y v) → ¬ ∀ c ∈ cs, c.Holds y
  some : ∀ fuel reserved cs fs, findFeasibleSolutionReserving fuel reserved cs = .ok (some fs) →
    Good reserved cs fs
  fresh : ∀ reserved cs fs, Good reserved cs fs →
    ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) → v ≠ fs.objectiveVar
  feasible : ∀ reserved cs fs, Good reserved cs fs →
    ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y
  optimal : ∀ fuel reserved cs fs obj m, Good reserved cs fs →
    (∀ v ∈ obj.objective, v ∈ reserved) →
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) →
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y : Assignment, (∀ v, 0 ≤ y v) → (∀ c ∈ cs, c.Holds y) → obj.NoWorse (assignmentOf m) y
  unbounded : ∀ fuel reserved cs fs obj, Good reserved cs fs →
    (∀ v ∈ obj.objective, v ∈ reserved) →
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded →
    ∀ bound, ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound

theorem phaseSpec_of_phaseShape {Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop}
    (hp : PhaseShape Good) : PhaseSpec Good where
  none := fun fuel reserved cs h y hy =>
    let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
    hp.none fuel reserved cs h y' h0 hcs
  some := hp.some
  feasible := fun reserved cs fs objs hgood _ =>
    let ⟨y, h0, hcs⟩ := hp.feasible reserved cs fs hgood
    ⟨y, feasibleNonneg_of_nonneg hcs h0⟩
  optimal := fun fuel reserved cs fs objs obj m hgood hres hobj hrun => by
    obtain ⟨hcs, h0, hbest⟩ := hp.optimal fuel reserved cs fs obj m hgood (hres obj hobj) hrun
    have hz : ¬ Mentions objs cs fs.objectiveVar := by
      rintro (⟨o, ho, hv⟩ | hc)
      · exact hp.fresh reserved cs fs hgood _ (Or.inl (hres o ho _ hv)) rfl
      · exact hp.fresh reserved cs fs hgood _ (Or.inr hc) rfl
    exact isOptimalNonneg_of_forall_nonneg hobj (feasibleNonneg_of_nonneg_of_ne hz hcs h0) hbest
  unbounded := fun fuel reserved cs fs objs obj hgood hres hobj hrun =>
    isUnboundedNonneg_of_forall_exists_nonneg
      (hp.unbounded fuel reserved cs fs obj hgood (hres obj hobj) hrun)

#print axioms FeasibleNonneg.exists_nonneg
#print axioms isOptimalNonneg_of_forall_nonneg
#print axioms phaseSpec_of_phaseShape

end Linear.Simplex
