import Linear

/-! Reviewer (proof/phase-one, 969ac82), finding 3: after linearisation with `proof/transforms`
the proof of `le_maxVar` is `le_max?_getD` and `mem_collectAllVars`. Compiled in a trial merge
of 969ac82 and 6c62f9f, not in the phase-one worktree. Expected: no output. -/

set_option autoImplicit false

namespace Linear.Simplex

open Std

example {reserved : TreeSet Var} {cs : List PolyConstraint} {v : Var}
    (h : v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    v ≤ (reserved ∪ collectAllVars [] cs).max?.getD 0 := by
  refine le_max?_getD (TreeSet.mem_union_iff.mpr (h.imp_right fun hc => ?_))
  exact (mem_collectAllVars [] cs v).mpr (Or.inr hc)

end Linear.Simplex
