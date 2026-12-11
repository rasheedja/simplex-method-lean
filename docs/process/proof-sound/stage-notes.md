# Stage notes: phase two and the soundness assembly

## Stage 1: `foldr_induction` in `Proofs/LinearExpr.lean`

Added `foldr_induction` directly after `foldr_eq_add_evalLinear`, statement and
proof as in `review-scratch/Revision2.lean`; the doc comment has one more
clause naming its use ("`phase2ObjectiveRow` keeps 'the coefficient of `b` is
0' this way"), in the manner of its neighbour. Nothing else in the file is
touched. `nix develop -c lake build`: 52 jobs, no error, no warning. Before
starting I compiled `review-scratch/Revision2.lean` on the real base, as round
2 of the plan review asks: the two axiom lines and nothing else. I use
`Revision2.lean` as the source rather than `Hkeys.lean`: it is `Hkeys.lean`
with Revision 2 item 3 (the rename and the split of `twoPhaseSimplex_keys`)
applied, which the brief asks for.

## Stage 2: `Proofs/PhaseTwo.lean`

Written from the phase-two part of `Revision2.lean`, with the import line
added to `Linear.lean` after the last import; `lake build` is 54 jobs, no
error, no warning. All 24 theorems of parts 1a to 1g are there under the
plan's names, with Revision 2's `hkeys` and the rename to
`holds_of_feasiblePoint_phase2`. One statement is reshaped:
`value_phase2ObjectiveRow_of_sat` takes `obj` implicitly, since its hypothesis
`hz : z ∉ obj.objective` determines it. The 11 bare `simp`/`simp_all`/`simpa`
calls of the scratch are gone: the two `split <;> simp_all <;> grind` endings
of the main theorems are a `by_cases` on `isMax obj = true` closed by
`ite_eq_left`/`ite_eq_right` and `Rat.neg_le_neg_iff`/`Rat.neg_lt_neg_iff`;
the "a displayed dictionary is not unbounded" case of
`optimizeFeasibleSystem_eq_ok_unbounded` cites
`exists_displayResults_eq_optimal`, so `displayResults` is unfolded in one
lemma only; the rest are `rw` with `ite_eq_left`/`ite_eq_right` or `simp only`
with the lemmas `simp?` named. `if_pos`/`if_neg` are deprecated in this
toolchain and would warn; the library already uses `ite_eq_left`/`ite_eq_right`.

## Stage 3: `Proofs/Sound.lean`

Written from the assembly part of `Revision2.lean`; it compiles with no
warning against stage 2. 15 theorems: `exists_reserved_twoPhaseSimplex_iff`
(the one place `twoPhaseSimplex` is unfolded), the four phase lemmas in the
terms of the transformed problem, `twoPhaseSimplex_eq_ok_cases`,
`exists_of_mem_objectiveResults`, the joint lemma
`twoPhaseSimplex_optimal_and_keys`, the six field theorems
`twoPhaseSimplex_infeasible`, `_feasible`, `_objectives`, `_optimal`, `_keys`,
`_unbounded`, and `theorem solve_sound (fuel : Nat) : Sound (solve fuel)` at
the end. No statement differs from Revision 2 and the round-2 review; the
proofs are the scratch's, which had no bare `simp` here, with two over-long
lines rewrapped. The module doc says what is proved (every answer true, for
every fuel) and what is not (that an answer is given; with fuel 0 the solver
answers only the problems it can decide without pivoting, and `solve_sound 0`
says only that those few answers are true). (This sentence first said that
`solve 0` never answers, which is false; corrected after review round 1,
finding 1, with the module doc.)

## Stage 4: `Proofs/Termination.lean`

Written from the termination part of `Revision2.lean`, with the last two
import lines added to `Linear.lean`; `nix develop -c lake build` is 58 jobs,
no error, no warning. Four theorems: `twoPhaseSimplex_error` (no hypothesis),
the helper `exists_fuel_forall_mem`, `terminates_of_simplexPivot` and
`solve_correct_of_simplexPivot`, the last two conditional on the one statement
`∀ z d, d.Feasible z → z ∈ d → ∃ fuel r, simplexPivot fuel z d = .ok r`,
written out in both. Statements and proofs are the scratch's. The module doc
says that the hypothesis is open, so `Terminates solve` and `Correct solve`
are not theorems of this development yet.
