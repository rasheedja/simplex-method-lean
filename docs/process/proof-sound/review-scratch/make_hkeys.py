"""Reviewer's check for point 5 of plan-review-round1.md: the phase-two theorems with the
hypothesis on the objective weakened from "its keys are reserved" to "its keys are reserved or
are keys of a constraint", which is all `Represents.fresh` asks. Writes review-scratch/Hkeys.lean:
the planner's three parts with that one hypothesis changed (PhaseTwo part) and the call sites
adapted (Sound and Termination parts), on the real merged libraries, plus the consumer the
change is for. Run from the lean-sound worktree root."""
HERE = "docs/process/proof-sound/"
two = open(HERE + "scratch/PhaseTwo.lean.in").read()
old = "(hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)"
new = "(hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs)"
n_stmt = two.count(old)
two = two.replace(old, new)
calls = [("(Or.inl (hkeys _ hm))", "(hkeys _ hm)"),
         ("(Or.inl (hkeys v ((mem_signedObjective obj v).mp hv)))",
          "(hkeys v ((mem_signedObjective obj v).mp hv))"),
         ("(Or.inl (hkeys v hv))", "(hkeys v hv)")]
n_call = 0
for a, b in calls:
    n_call += two.count(a)
    two = two.replace(a, b)
assert "Or.inl (hkeys" not in two
sound = open(HERE + "scratch/Sound.lean.in").read()
for a, b in [("optimizeFeasibleSystem_optimal h (hres obj hobj) hrun",
              "optimizeFeasibleSystem_optimal h (fun v hv => Or.inl (hres obj hobj v hv)) hrun"),
             ("optimizeFeasibleSystem_unbounded h hkeys hrun bound",
              "optimizeFeasibleSystem_unbounded h (fun v hv => Or.inl (hkeys v hv)) hrun bound")]:
    assert sound.count(a) == 1, a
    sound = sound.replace(a, b)
term = open(HERE + "scratch/Termination.lean.in").read()
a = "(hres tObj (List.of_mem_zip hpair).2)"
assert term.count(a) == 2
term = term.replace(a, "(fun v hv => Or.inl (hres tObj (List.of_mem_zip hpair).2 v hv))")
tail = '''
/-! # The consumer the weaker hypothesis is for: phase one and phase two called one after the
other, with no reserved id, for an objective over the variables of the constraints. With the
plan's hypothesis (`v ∈ reserved`, here `v ∈ ∅`) these would hold for the empty objective
only. -/

namespace Linear.Simplex

open Std

example {fuel fuel' : Nat} {cs : List PolyConstraint} {fs : FeasibleSystem}
    {obj : ObjectiveFunction} (hobj : ∀ v, v ∈ obj.objective → ∃ c ∈ cs, v ∈ c.lhs)
    (h1 : findFeasibleSolution fuel cs = .ok (some fs)) {m : VarLitMap}
    (h2 : optimizeFeasibleSystem fuel' obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y :=
  optimizeFeasibleSystem_optimal (findFeasibleSolution_some h1) (fun v hv => Or.inr (hobj v hv)) h2

example {fuel fuel' : Nat} {cs : List PolyConstraint} {fs : FeasibleSystem}
    {obj : ObjectiveFunction} (hobj : ∀ v, v ∈ obj.objective → ∃ c ∈ cs, v ∈ c.lhs)
    (h1 : findFeasibleSolution fuel cs = .ok (some fs))
    (h2 : optimizeFeasibleSystem fuel' obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound :=
  optimizeFeasibleSystem_unbounded (findFeasibleSolution_some h1)
    (fun v hv => Or.inr (hobj v hv)) h2 bound

end Linear.Simplex

open Linear.Simplex in
#print axioms solve_sound
open Linear.Simplex in
#print axioms solve_correct_of_simplexPivot
'''
open(HERE + "review-scratch/Hkeys.lean", "w").write(
    "import Linear\n\nset_option autoImplicit false\n" + two + sound + term + tail)
print("statements changed:", n_stmt, "; call sites in the phase-two part:", n_call,
      "; in the assembly: 2; in the termination part: 2")
