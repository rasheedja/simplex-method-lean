import Linear

/-! Plan review, round 2: Revision 2 item 5 says to use `SpecSanity.holds_congr c x y h` in place
of a new `holds_congr`. Both directions of the scratch's `PolyConstraint.holds_congr`
(`scratch/All.lean:25`) from it, on this base. Expected: one `#print axioms` line. -/

set_option autoImplicit false

namespace Linear.Simplex

theorem holds_congr_from_specSanity {c : PolyConstraint} {x y : Assignment}
    (h : ∀ v, v ∈ c.lhs → x v = y v) : c.Holds x ↔ c.Holds y :=
  ⟨SpecSanity.holds_congr c x y h, SpecSanity.holds_congr c y x fun v hv => (h v hv).symm⟩

end Linear.Simplex

#print axioms Linear.Simplex.holds_congr_from_specSanity
