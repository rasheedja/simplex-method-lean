import Linear.Simplex.Proofs.LinearExpr

/-!
# Scratch: how `FeasibleNonneg` meets "non-negative everywhere but `z`"

Added after the plan was handed over; `plan.md` does not mention this file.
Run with `nix develop -c lake env lean docs/process/proof-transforms/scratch/Bridge.lean`.

The dictionary-level predicate of branch `proof/simplex-pivot` is

    def Dict.FeasiblePoint (z : Var) (dict : Dict) (x : Assignment) : Prop :=
      Dict.Sat dict x ∧ ∀ var, var ≠ z → 0 ≤ x var

(`Proofs/Feasible.lean` there): non-negative at every variable other than the
objective variable `z`. The plan's interface asks for non-negativity on the
mentioned variables only. The two lemmas below are all that is needed to go
between them; both would live in the planned `Proofs/Nonneg.lean`.

`FeasibleNonneg` is copied from the plan, because one scratch file cannot
import another.
-/

namespace Linear.Simplex

set_option autoImplicit false

/-- Copied from `plan.md`. -/
def FeasibleNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (y : Assignment) : Prop :=
  (∀ c ∈ constraints, c.Holds y) ∧ ∀ var, Mentions objs constraints var → 0 ≤ y var

/-- **From the phases to the interface.** A point that satisfies the
constraints and is non-negative everywhere except at `z` is `FeasibleNonneg`,
if the problem does not mention `z`. This is the reported point of phase two:
`z` is the objective variable, which the solver allocates above every reserved
id and every constraint variable. -/
theorem feasibleNonneg_of_nonneg_of_ne {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} {z : Var} (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var)
    (hz : ¬ Mentions objs cs z) : FeasibleNonneg objs cs y :=
  ⟨hcs, fun var hvar => h0 var (fun e => hz (e ▸ hvar))⟩

/-- **From the interface to the phases.** A `FeasibleNonneg` point can be
taken non-negative everywhere: set the variables the problem does not mention
to 0. Nothing the problem can see changes. This is the competitor `y'` in
`IsOptimalNonneg`, and the witness in `IsUnboundedNonneg` read backwards. -/
theorem FeasibleNonneg.exists_nonneg {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (h : FeasibleNonneg objs cs y) :
    ∃ y' : Assignment, (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var := by
  classical
  have hagree : ∀ var, Mentions objs cs var →
      (fun var => if Mentions objs cs var then y var else 0) var = y var := by
    intro var hvar
    simp only [hvar, ↓reduceIte]
  refine ⟨fun var => if Mentions objs cs var then y var else 0, ?_, ?_, hagree⟩
  · intro var
    by_cases hvar : Mentions objs cs var
    · simp only [hvar, ↓reduceIte]
      exact h.2 var hvar
    · simp only [hvar, ↓reduceIte]
      exact Rat.le_refl
  · intro c hc
    exact SpecSanity.holds_congr c y _
      (fun var hvar => (hagree var (Or.inr ⟨c, hc, hvar⟩)).symm) (h.1 c hc)

/-- So the problem has a `FeasibleNonneg` point exactly when it has a point
that is non-negative everywhere: the two readings of "the transformed problem
is feasible" agree. -/
theorem exists_feasibleNonneg_iff {objs : List ObjectiveFunction} {cs : List PolyConstraint} :
    (∃ y, FeasibleNonneg objs cs y) ↔ ∃ y : Assignment, (∀ c ∈ cs, c.Holds y) ∧ ∀ var, 0 ≤ y var :=
  ⟨fun ⟨_, h⟩ => let ⟨y', h0, hcs, _⟩ := h.exists_nonneg; ⟨y', hcs, h0⟩,
    fun ⟨y, hcs, h0⟩ => ⟨y, hcs, fun var _ => h0 var⟩⟩

#print axioms feasibleNonneg_of_nonneg_of_ne
#print axioms FeasibleNonneg.exists_nonneg
#print axioms exists_feasibleNonneg_iff

end Linear.Simplex
