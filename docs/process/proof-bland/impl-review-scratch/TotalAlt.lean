import Linear

/-! Reviewer, for the review of the final-branch plan: the total solver defined from the two
facts the search needs (`solve_terminates`, `solve_fuelMonotone`) and not from projections of
`solve_correct`. `twoPhaseSimplexTotal_sound` is still `sound_totalByDoubling solve_correct`:
the two proofs of `Terminates solve` are equal by proof irrelevance. Compiles on fd728b2. -/
namespace Linear.Simplex
theorem solve_terminates : Terminates solve := terminates_of_simplexPivot simplexPivot_terminates
theorem solve_correct : Correct solve := solve_correct_of_simplexPivot simplexPivot_terminates
/-- the definition stated with the two facts the search needs, and nothing of soundness -/
def twoPhaseSimplexTotal : TotalSolver :=
  SpecTerminationSanity.totalByDoubling solve solve_terminates solve_fuelMonotone
theorem twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver :=
  SpecTerminationSanity.sound_totalByDoubling solve_correct
theorem twoPhaseSimplexTotal_agrees {fuel : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {result : SimplexResult}
    (h : solve fuel domainMap objs constraints = some result) :
    twoPhaseSimplexTotal domainMap objs constraints = result := by
  obtain ⟨fuel', hf⟩ := SpecTerminationSanity.totalByDoubling_is_an_answer solve
    solve_terminates solve_fuelMonotone domainMap objs constraints
  exact SpecTerminationSanity.answer_unique solve_fuelMonotone hf h
end Linear.Simplex
#print axioms Linear.Simplex.twoPhaseSimplexTotal_sound
