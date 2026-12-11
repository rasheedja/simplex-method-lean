import Linear

/-!
Implementation review of `proof/sound` (round 1), point 3: negative controls. Reviewer's
scratch.

    nix develop -c lake env lean docs/process/proof-sound/impl-review-scratch/Controls.lean

Each control is a pair. The first `example` states what the library proves and is closed by the
library's theorem. The second states something else, wrong, and checks with `fail_if_success`
that the same theorem does NOT close it. Expected: no error; the `#eval` lines at the end.
-/

open Linear.Simplex Std

-- the hypotheses of a control are used inside `fail_if_success` only
set_option linter.unusedVariables false

section
variable {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
  {cs : List PolyConstraint} {result : SimplexResult}

/-! 1. `Sound.infeasible`, and its confusion with "feasible". -/
example (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hnone : result.feasibleSystem = none)
    (x : Assignment) : ¬ Feasible dm objs cs x := twoPhaseSimplex_infeasible h hnone x

example (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) (x : Assignment) : True := by
  fail_if_success (have : ¬ Feasible dm objs cs x := twoPhaseSimplex_infeasible h hsome x)
  trivial

/-! 2. `Sound.optimal`: optimal for the result's own objective, not for another objective of
the list, and at the reported point, not at another point. -/
example (h : twoPhaseSimplex fuel dm objs cs = .ok result) {r : ObjectiveResult}
    (hr : r ∈ result.objectiveResults) {m : VarLitMap} (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) := twoPhaseSimplex_optimal h hr hm

example (h : twoPhaseSimplex fuel dm objs cs = .ok result) {r r' : ObjectiveResult}
    (hr : r ∈ result.objectiveResults) (_hr' : r' ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) : True := by
  fail_if_success
    (have : IsOptimal dm objs cs r'.objectiveFunction (assignmentOf m) :=
      twoPhaseSimplex_optimal h hr hm)
  trivial

example (h : twoPhaseSimplex fuel dm objs cs = .ok result) {r : ObjectiveResult}
    (hr : r ∈ result.objectiveResults) {m m' : VarLitMap} (hm : r.outcome = .optimal m) :
    True := by
  fail_if_success
    (have : IsOptimal dm objs cs r.objectiveFunction (assignmentOf m') :=
      twoPhaseSimplex_optimal h hr hm)
  trivial

/-! 3. `Sound.unbounded` needs the outcome to be "unbounded". -/
example (h : twoPhaseSimplex fuel dm objs cs = .ok result) {r : ObjectiveResult}
    (hr : r ∈ result.objectiveResults) (hu : r.outcome = .unbounded) :
    IsUnbounded dm objs cs r.objectiveFunction := twoPhaseSimplex_unbounded h hr hu

example (h : twoPhaseSimplex fuel dm objs cs = .ok result) {r : ObjectiveResult}
    (hr : r ∈ result.objectiveResults) {m : VarLitMap} (hm : r.outcome = .optimal m) : True := by
  fail_if_success
    (have : IsUnbounded dm objs cs r.objectiveFunction := twoPhaseSimplex_unbounded h hr hm)
  trivial

/-! 4. `Sound.keys` is about the caller's problem, not about fewer objectives. -/
example (h : twoPhaseSimplex fuel dm objs cs = .ok result) {r : ObjectiveResult}
    (hr : r ∈ result.objectiveResults) {m : VarLitMap} (hm : r.outcome = .optimal m) :
    ∀ var ∈ m, Mentions objs cs var := twoPhaseSimplex_keys h hr hm

example (h : twoPhaseSimplex fuel dm objs cs = .ok result) {r : ObjectiveResult}
    (hr : r ∈ result.objectiveResults) {m : VarLitMap} (hm : r.outcome = .optimal m) : True := by
  fail_if_success (have : ∀ var ∈ m, Mentions [] cs var := twoPhaseSimplex_keys h hr hm)
  trivial
end

/-! 5. `solve_sound` is about `solve`, the solver's own. It does not give `Sound` of another
solver, and it does not say that an answer is given. -/
example (fuel : Nat) : Sound (solve fuel) := solve_sound fuel

example (fuel : Nat) : True := by
  fail_if_success
    (have : Sound (fun _ _ _ => some { feasibleSystem := none, objectiveResults := [] }) :=
      solve_sound fuel)
  trivial

example : True := by
  fail_if_success (have : Terminates solve := fun dm objs cs => ⟨0, _, rfl⟩)
  trivial

/-! 6. The termination theorems are implications: without the hypothesis they give nothing,
and a weaker hypothesis (a fuel for ONE dictionary) is not accepted. -/
example : True := by
  fail_if_success (have : Terminates solve := terminates_of_simplexPivot)
  trivial

example (z₀ : Var) (d₀ : Dict)
    (h : d₀.Feasible z₀ → z₀ ∈ d₀ → ∃ fuel r, simplexPivot fuel z₀ d₀ = .ok r) : True := by
  fail_if_success (have : Correct solve := solve_correct_of_simplexPivot fun _ _ => h)
  trivial

/-! 7. `twoPhaseSimplex_error` gives `.outOfFuel`, not a contradiction: errors do happen. -/
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {err : SolverError}
    (h : twoPhaseSimplex fuel dm objs cs = .error err) : True := by
  fail_if_success (have : False := twoPhaseSimplex_error h)
  trivial

/-! ## For point 4: does `solve 0` ever answer? -/

def e (l : List (Var × SimplexNum)) : VarLitMapSum := TreeMap.ofList l
def nn : VarDomainMap := ⟨TreeMap.ofList [(1, nonNegative), (2, nonNegative)]⟩

def showAnswer : Option SimplexResult → String
  | none => "no answer"
  | some r => match r.feasibleSystem with
    | none => "infeasible"
    | some _ => s!"feasible, {r.objectiveResults.length} objective results: " ++
        toString (r.objectiveResults.map fun o => match o.outcome with
          | .unbounded => "unbounded"
          | .optimal m => s!"optimal {m.toList}")

-- fuel 0, no objective, a constraint that needs no artificial variable: answers "feasible"
#eval showAnswer (solve 0 nn [] [.leq (e [(1, 1), (2, 1)]) 4])
-- fuel 0, a constant constraint that cannot hold: answers "infeasible"
#eval showAnswer (solve 0 nn [.max (e [(1, 1)])] [.leq (e [(1, 0)]) (-1)])
-- fuel 0, one objective: no answer
#eval showAnswer (solve 0 nn [.max (e [(1, 1)])] [.leq (e [(1, 1), (2, 1)]) 4])
-- fuel 1: one objective that is optimal at the start, no pivot: answers
#eval showAnswer (solve 1 nn [.max (e [(1, -1)])] [.leq (e [(1, 1), (2, 1)]) 4])
-- fuel 1 and fuel 2: one objective that needs one pivot
#eval showAnswer (solve 1 nn [.max (e [(1, 1)])] [.leq (e [(1, 1), (2, 1)]) 4])
#eval showAnswer (solve 2 nn [.max (e [(1, 1)])] [.leq (e [(1, 1), (2, 1)]) 4])
