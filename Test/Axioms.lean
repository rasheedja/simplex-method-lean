import Linear

/-!
# The axioms of the main theorems

`#print axioms` lists the axioms a theorem depends on, and `#guard_msgs`
compares the list with the comment above it. So the build of this file fails
when a theorem named here comes to depend on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, the three axioms of Lean's standard
library. An unfinished proof would show here as one more axiom.
-/

/-! ## Soundness (`Proofs/Sound.lean`) -/

/-- info: 'Linear.Simplex.solve_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.solve_sound

/-! ## Termination of the pivoting loop (`Proofs/SimplexPivotTermination.lean`) -/

/-- info: 'Linear.Simplex.simplexPivot_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.simplexPivot_terminates

/--
info: 'Linear.Simplex.simplexPivot_terminates_of_varsBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.simplexPivot_terminates_of_varsBelow

/-! ## Termination and total correctness of the fueled solver (`Proofs/Termination.lean`) -/

/-- info: 'Linear.Simplex.twoPhaseSimplex_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.twoPhaseSimplex_error

/-- info: 'Linear.Simplex.solve_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.solve_terminates

/-- info: 'Linear.Simplex.solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.solve_correct

/-! ## The solver with no fuel (`Solver/Total.lean`) -/

/-- info: 'Linear.Simplex.twoPhaseSimplexTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.twoPhaseSimplexTotal

/--
info: 'Linear.Simplex.twoPhaseSimplexTotal_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.twoPhaseSimplexTotal_sound

/--
info: 'Linear.Simplex.twoPhaseSimplexTotal_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.twoPhaseSimplexTotal_agrees

/--
info: 'Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok

/-! ## A further objective (`Proofs/FurtherObjective.lean`) -/

/--
info: 'Linear.Simplex.twoPhaseSimplex_transforms_originalVars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.twoPhaseSimplex_transforms_originalVars

/--
info: 'Linear.Simplex.twoPhaseSimplex_further_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.twoPhaseSimplex_further_optimal

/--
info: 'Linear.Simplex.twoPhaseSimplex_further_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.twoPhaseSimplex_further_keys

/--
info: 'Linear.Simplex.twoPhaseSimplex_further_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.twoPhaseSimplex_further_unbounded

/-! ## `optimizeFurther` (`Proofs/OptimizeFurther.lean`) -/

/--
info: 'Linear.Simplex.optimizeFurther_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_optimal

/-- info: 'Linear.Simplex.optimizeFurther_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_keys

/--
info: 'Linear.Simplex.optimizeFurther_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_unbounded

/--
info: 'Linear.Simplex.optimizeFurther_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_infeasible

/--
info: 'Linear.Simplex.optimizeFurther_notOriginalVars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_notOriginalVars

/--
info: 'Linear.Simplex.optimizeFurther_rejects_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_rejects_iff

/--
info: 'Linear.Simplex.optimizeFurther_no_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_no_outcome_iff

/--
info: 'Linear.Simplex.optimizeFurther_of_mem_objectiveResults' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_of_mem_objectiveResults

/-- info: 'Linear.Simplex.optimizeFurther_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_error

/--
info: 'Linear.Simplex.optimizeFurther_terminates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurther_terminates

/-! ## `optimizeFurther` with no fuel (`Solver/Total.lean`) -/

/-- info: 'Linear.Simplex.optimizeFurtherTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal

/--
info: 'Linear.Simplex.optimizeFurtherTotal_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_agrees

/--
info: 'Linear.Simplex.optimizeFurtherTotal_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_optimal

/--
info: 'Linear.Simplex.optimizeFurtherTotal_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_keys

/--
info: 'Linear.Simplex.optimizeFurtherTotal_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_unbounded

/--
info: 'Linear.Simplex.optimizeFurtherTotal_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_infeasible

/--
info: 'Linear.Simplex.optimizeFurtherTotal_notOriginalVars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_notOriginalVars

/--
info: 'Linear.Simplex.optimizeFurtherTotal_rejects_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_rejects_iff

/--
info: 'Linear.Simplex.optimizeFurtherTotal_no_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_no_outcome_iff

/--
info: 'Linear.Simplex.optimizeFurtherTotal_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Linear.Simplex.optimizeFurtherTotal_outcome_iff
