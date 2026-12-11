import Linear

/-! `#print axioms` for every theorem this branch adds: the four general
lemmas of the shared files, then `Proofs/Bland.lean`, then
`Proofs/SimplexPivotTermination.lean`, each in file order. -/

-- `Proofs/MapLemmas.lean` and `Proofs/LinearExpr.lean`
#print axioms Linear.Simplex.not_mul_pos_of_pos_of_neg
#print axioms Linear.Simplex.neg_of_mul_pos_of_nonpos
#print axioms Linear.Simplex.exists_mul_pos_of_evalLinear_pos
#print axioms Linear.Simplex.le_of_minKey?_filter_eq_some

-- `Proofs/Bland.lean`
#print axioms Linear.Simplex.Dict.direction_of_getElem?_eq_some
#print axioms Linear.Simplex.Dict.direction_of_not_mem
#print axioms Linear.Simplex.Dict.extend_single_eq_add_mul
#print axioms Linear.Simplex.Dict.coeff_eq_evalLinear_direction
#print axioms Linear.Simplex.Dict.exists_mul_direction_pos
#print axioms Linear.Simplex.le_of_coeff_pos_of_minKey?_filter_eq_some
#print axioms Linear.Simplex.PivotStep.entering
#print axioms Linear.Simplex.PivotStep.leaving
#print axioms Linear.Simplex.PivotStep.mem_iff
#print axioms Linear.Simplex.PivotStep.leaving_mem
#print axioms Linear.Simplex.PivotStep.entering_not_mem
#print axioms Linear.Simplex.PivotStep.entering_mem
#print axioms Linear.Simplex.PivotStep.leaving_not_mem
#print axioms Linear.Simplex.PivotStep.feasible
#print axioms Linear.Simplex.PivotStep.sat_iff
#print axioms Linear.Simplex.PivotStep.constants
#print axioms Linear.Simplex.PivotStep.objective_le
#print axioms Linear.Simplex.PivotStep.extend_zero_eq
#print axioms Linear.Simplex.IsRun.feasible
#print axioms Linear.Simplex.IsRun.sat_iff
#print axioms Linear.Simplex.IsRun.objective_le
#print axioms Linear.Simplex.IsRun.mem_of_mem
#print axioms Linear.Simplex.IsRun.not_mem_of_not_mem
#print axioms Linear.Simplex.IsRun.shift
#print axioms Linear.Simplex.exists_max_lt
#print axioms Linear.Simplex.IsRun.basis_ne
#print axioms Linear.Simplex.IsRun.basis_ne_of_lt

-- `Proofs/SimplexPivotTermination.lean`
#print axioms Linear.Simplex.exists_bound_of_list
#print axioms Linear.Simplex.Dict.exists_varsBelow
#print axioms Linear.Simplex.Dict.VarsBelow.lt_of_mem
#print axioms Linear.Simplex.pivot_varsBelow
#print axioms Linear.Simplex.IsRun.varsBelow
#print axioms Linear.Simplex.basisCode_lt
#print axioms Linear.Simplex.mem_iff_of_basisCode_eq
#print axioms Linear.Simplex.not_injective_of_lt
#print axioms Linear.Simplex.IsRun.length_lt
#print axioms Linear.Simplex.pivot_ne_outOfFuel
#print axioms Linear.Simplex.exists_isRun_of_outOfFuel
#print axioms Linear.Simplex.simplexPivot_terminates_of_varsBelow
#print axioms Linear.Simplex.simplexPivot_terminates
