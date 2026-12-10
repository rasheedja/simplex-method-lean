import Linear

/-!
Review round 1 (proof/simplex-pivot), item 4: the two consumers of this branch, sketched with
the library as it is at f8ab57c.

    nix develop -c lake env lean docs/process/proof-simplex-pivot/review-scratch/Consumers.lean

(a) Phase one's verdict from the constant of the result's objective row, given that at every
    solution of the start dictionary `z` is minus the sum of the artificial variables.
(b) Phase two's two answers, given that at every solution `z` is the value of the signed
    objective.

`Dict.Feasible`, `Dict.FeasiblePoint`, `Dict.Sat`, `Dict.extend` and `simplexPivot` are never
unfolded. Expected: no errors, no warnings, no output.
-/

set_option autoImplicit false

namespace ReviewConsumers

open Linear.Simplex Std

/-! ## (a) Phase one -/

section PhaseOne

variable {fuel : Nat} {z : Var} {d d' : Dict} {arts : List Var}

/-- At a feasible point the artificial variables are non-negative, so their sum is. -/
theorem sum_arts_nonneg (hz : z ∉ arts) {y : Assignment} (hy : d.FeasiblePoint z y) :
    0 ≤ (arts.map y).sum :=
  sum_map_nonneg arts y fun _ ha => hy.nonneg fun h => hz (h ▸ ha)

/-- So the phase-one objective is at most 0 at every feasible point. -/
theorem objective_nonpos (hobj : ∀ x, d.Sat x → x z = -(arts.map x).sum) (hz : z ∉ arts)
    {y : Assignment} (hy : d.FeasiblePoint z y) : y z ≤ 0 := by
  have hsum := sum_arts_nonneg hz hy
  rw [hobj y hy.sat]
  grind

/-- A feasible point with objective value 0 has every artificial variable at 0. -/
theorem arts_eq_zero (hobj : ∀ x, d.Sat x → x z = -(arts.map x).sum) (hz : z ∉ arts)
    {y : Assignment} (hy : d.FeasiblePoint z y) (hzero : y z = 0) : ∀ a ∈ arts, y a = 0 := by
  have hsum : (arts.map y).sum = 0 := by
    have h := hobj y hy.sat
    grind
  exact (sum_map_eq_zero_iff_of_nonneg arts y fun _ ha => hy.nonneg fun h => hz (h ▸ ha)).mp hsum

/-- **The "unbounded" answer cannot happen in phase one**: the objective is at most 0. -/
theorem phaseOne_not_unbounded (hf : d.Feasible z)
    (hobj : ∀ x, d.Sat x → x z = -(arts.map x).sum) (hz : z ∉ arts)
    (h : simplexPivot fuel z d = .ok none) : False := by
  obtain ⟨y, hy, hlt⟩ := simplexPivot_unbounded hf h 0
  exact absurd (objective_nonpos hobj hz hy) (Rat.not_le.mpr hlt)

/-- **Phase one's verdict.** The run returned `d'`, and `c` is the constant of its objective
row, which is what the solver reads (`TwoPhase.lean:339-358`):

* `c ≤ 0`, so the solver's third branch ("positive: impossible") is not reached;
* if `c < 0`, no feasible point of the start dictionary has every artificial variable at 0:
  "infeasible" is true;
* if `c = 0`, the basic solution of `d'` is a feasible point of the start dictionary with
  every artificial variable at 0, and every artificial variable that is basic in `d'` has a
  row with constant 0, so `removeBasic` does not throw (`TwoPhase.lean:186-187`). -/
theorem phaseOne_verdict (hf : d.Feasible z)
    (hobj : ∀ x, d.Sat x → x z = -(arts.map x).sum) (hz : z ∉ arts)
    (h : simplexPivot fuel z d = .ok (some d')) :
    ∃ rowz', d'[z]? = some rowz' ∧ d'.Feasible z ∧ rowz'.constant ≤ 0 ∧
      (rowz'.constant < 0 → ∀ y, d.FeasiblePoint z y → ¬ ∀ a ∈ arts, y a = 0) ∧
      (rowz'.constant = 0 →
        d.FeasiblePoint z (d'.extend (fun _ => 0)) ∧
        (∀ a ∈ arts, d'.extend (fun _ => 0) a = 0) ∧
        ∀ a ∈ arts, ∀ row, d'[a]? = some row → row.constant = 0) := by
  obtain ⟨rowz', hz', hf', -, hpoint, hval, hbound⟩ := simplexPivot_optimal hf h
  have hle : rowz'.constant ≤ 0 := hval ▸ objective_nonpos hobj hz hpoint
  refine ⟨rowz', hz', hf', hle, fun hneg y hy hall => ?_, fun hzero => ?_⟩
  · -- every artificial variable is 0, so the objective value is 0, above the optimum
    have hsum : (arts.map y).sum = 0 := sum_map_eq_zero arts y hall
    have hyz := hobj y hy.sat
    have hb := hbound y hy
    grind
  · have hall := arts_eq_zero hobj hz hpoint (hval.trans hzero)
    refine ⟨hpoint, hall, fun a ha row hrow => ?_⟩
    rw [← d'.extend_zero_of_getElem?_eq_some hrow]
    exact hall a ha

end PhaseOne

/-! ## (b) Phase two -/

section PhaseTwo

variable {fuel : Nat} {z : Var} {d d' : Dict} {obj : VarLitMapSum}

/-- **Phase two, "optimal".** The basic solution of the returned dictionary is a feasible
point of the start dictionary, and no feasible point has a larger value of the signed
objective. Its value at a basic variable is the constant `displayResults` reports. -/
theorem phaseTwo_optimal (hf : d.Feasible z) (hobj : ∀ x, d.Sat x → x z = evalLinear obj x)
    (h : simplexPivot fuel z d = .ok (some d')) :
    d.FeasiblePoint z (d'.extend (fun _ => 0)) ∧
      (∀ y, d.FeasiblePoint z y → evalLinear obj y ≤ evalLinear obj (d'.extend (fun _ => 0))) ∧
      ∀ v row, d'[v]? = some row → d'.extend (fun _ => 0) v = row.constant := by
  obtain ⟨rowz', -, -, -, hpoint, hval, hbound⟩ := simplexPivot_optimal hf h
  refine ⟨hpoint, fun y hy => ?_, fun v row hv => d'.extend_zero_of_getElem?_eq_some hv⟩
  rw [← hobj y hy.sat, ← hobj _ hpoint.sat, hval]
  exact hbound y hy

/-- **Phase two, "unbounded".** -/
theorem phaseTwo_unbounded (hf : d.Feasible z) (hobj : ∀ x, d.Sat x → x z = evalLinear obj x)
    (h : simplexPivot fuel z d = .ok none) :
    ∀ bound, ∃ y, d.FeasiblePoint z y ∧ bound < evalLinear obj y := by
  intro bound
  obtain ⟨y, hy, hlt⟩ := simplexPivot_unbounded hf h bound
  exact ⟨y, hy, hobj y hy.sat ▸ hlt⟩

/-- **Phase two does not report "impossible"**, once the objective row is in the start
dictionary; phase two inserts it (`TwoPhase.lean:441`). -/
theorem phaseTwo_error {row : DictValue} {err : SolverError}
    (hf : Dict.Feasible z (d.insert z row))
    (h : simplexPivot fuel z (d.insert z row) = .error err) : err = .outOfFuel :=
  simplexPivot_error hf TreeMap.mem_insert_self h

end PhaseTwo

end ReviewConsumers
