import Linear.Simplex.Spec

/-!
# Review round 1: `Sound` with the proposed changes applied

`SoundProposed` is the current `Sound` plus the `keys` field of finding 1 and the
doc comment of finding 3, under another name so that both can be compared. The
five existing fields are copied unchanged.

Build: `nix develop -c lake env lean docs/process/spec-review/scratch/Proposed.lean`
-/

open Linear.Simplex

namespace SpecReview

/-- Every answer the solver gives is true.

Not claimed: that the solver answers at all (`none` is always allowed); which
optimal point is reported when several exist; anything about the contents of
`feasibleSystem` beyond `none`/`some` (it describes the solver's internal,
transformed problem, not the caller's). -/
structure SoundProposed (solve : Solver) : Prop where
  /-- "Infeasible" means there is no feasible point. -/
  infeasible : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    result.feasibleSystem = none →
    ∀ x, ¬ Feasible domainMap objs constraints x
  /-- "Feasible" means there is a feasible point. -/
  feasible : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    result.feasibleSystem.isSome →
    ∃ x, Feasible domainMap objs constraints x
  /-- A feasible answer has one result per requested objective, in order. -/
  objectives : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    result.feasibleSystem.isSome →
    result.objectiveResults.map (·.objectiveFunction) = objs
  /-- "Optimal" means the reported point is feasible and no feasible point is better. -/
  optimal : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    ∀ r ∈ result.objectiveResults, ∀ varValMap, r.outcome = .optimal varValMap →
    IsOptimal domainMap objs constraints r.objectiveFunction (assignmentOf varValMap)
  /-- An optimal answer assigns values only to variables the problem mentions. -/
  keys : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    ∀ r ∈ result.objectiveResults, ∀ varValMap, r.outcome = .optimal varValMap →
    ∀ var ∈ varValMap, Mentions objs constraints var
  /-- "Unbounded" means feasible points reach arbitrarily good objective values. -/
  unbounded : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    ∀ r ∈ result.objectiveResults, r.outcome = .unbounded →
    IsUnbounded domainMap objs constraints r.objectiveFunction

/-- The proposal only adds an obligation. -/
theorem sound_of_soundProposed {solve : Solver} (h : SoundProposed solve) : Sound solve :=
  ⟨h.infeasible, h.feasible, h.objectives, h.optimal, h.unbounded⟩

/-- The accepted trivial solver still passes. -/
theorem soundProposed_none : SoundProposed (fun _ _ _ => none) := by
  constructor <;> intro _ _ _ _ h <;> simp at h

#print SoundProposed

end SpecReview
