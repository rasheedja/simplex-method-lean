# Plan: `simplifySystem` and the constant-constraint handling keep the solutions

Branch `proof/simplify-system`, branched from `proof/pivot` (it runs in
parallel with `proof/simplex-pivot` and touches different files; the
orchestrator linearises the two afterwards).

## Intention

Before phase one builds a tableau, the solver rewrites the constraint list
three times: `simplifySystem` merges constraints that share a left-hand side
and right-hand side; constant constraints that cannot hold make the system
infeasible at once (`contradictingConstantConstraints`); and the remaining
constant constraints are dropped (`variableConstraints` in `runPhaseOne`).
Prove that none of this changes which assignments satisfy the system. The
phase-one branch will cite these results and never look inside
`simplifySystem` again.

No algorithm, spec or test file is edited.

## Theorems (`Linear/Simplex/Proofs/SimplifySystem.lean`)

Throughout, `x : Assignment` is arbitrary: no sign condition.

1. **`simplifySystem` keeps the solutions.**
   ```lean
   theorem simplifySystem_holds_iff (constraints : List PolyConstraint) (x : Assignment) :
       (∀ c ∈ simplifySystem constraints, c.Holds x) ↔ (∀ c ∈ constraints, c.Holds x)
   ```
2. **`simplifySystem` introduces nothing.** Every constraint of the output is
   an input constraint or the `eq` of an input constraint's two sides
   (`mem_simplifySystem`, already proved in
   `docs/process/port-algorithm/review-scratch/`); hence every key of an
   output left-hand side is a key of some input left-hand side, stated as:
   `c ∈ simplifySystem constraints → ∃ c' ∈ constraints, c.lhs = c'.lhs ∧ c.rhs = c'.rhs`.
3. **Constant constraints.**
   - `isConstantConstraint c = true ↔ ∀ v, coeff c.lhs v = 0`, and then
     `evalLinear c.lhs x = 0` for every `x`.
   - For a constant constraint, `isContradiction c = true ↔ ¬ c.Holds x`
     (for every `x`; the right side does not depend on `x`).
4. **A contradiction means no solution.**
   ```lean
   theorem not_holds_of_contradictingConstantConstraints_ne_nil
       (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
       ¬ ∀ c ∈ constraints, c.Holds x
   ```
5. **Dropping the remaining constant constraints keeps the solutions.**
   ```lean
   theorem variableConstraints_holds_iff
       (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
       (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
         ↔ (∀ c ∈ constraints, c.Holds x)
   ```
   The filter expression must be syntactically the one `runPhaseOne` uses, so
   that the phase-one proof can rewrite with it; check against
   `Solver/TwoPhase.lean` and say so in the report.
6. **Every surviving constraint has a variable.** Under the filter of item 5,
   each remaining constraint has some `v` with `coeff c.lhs v ≠ 0`.

## How

The proof of item 1 needs an invariant over `mapAccumL emitAtKey`. Suggested
route: characterise, for a key `k`, what the constraints of the input carrying
`k` say (a subset of `≤`, `≥`, `=` at that left-hand side and right-hand
side), and show the emitted constraints for `k` say the same. The pieces:
equal `constraintKey`s give equal `evalLinear` and equal `rhs`
(`evalLinear_eq_of_constraintKey_eq`, in the same scratch folder);
`simplifySystem.summaries` records, per key, the first relation and whether
another relation occurs (lemmas about `insertWith` in `Proofs/MapLemmas.lean`);
`firstOccurrence` emits `eq` exactly when two different relations, or an `eq`,
occur, which is when the conjunction of the key's constraints is the equation.
The `Util` review found `firstKindCount > 1` in `repeatsFirstKind` redundant;
the proof should not need to show that. If a different route is cleaner, take
it and say so.

## Rules

As for the other proof branches: core and `Std` only, no
`sorry`/`axiom`/`native_decide`/`unsafe`/`partial`, standard axioms only, no
warnings, `autoImplicit false`, a doc comment on every theorem, `simp only`
and named lemmas. The file sits in `namespace Linear.Simplex` (needed for the
scoped `Ord` instances behind `Std.TreeMap ConstraintKey _`). A missing
general lemma about maps or lists goes into `Proofs/MapLemmas.lean` and is
listed in the report. Statements may be adjusted in form but not weakened.

## Out of scope

Slack and artificial variables, tableaux, anything after `variableConstraints`.

## Verification and report

Clean-directory `lake build` and `lake build Test`; banned-word grep;
`#print axioms` for every new theorem in
`docs/process/proof-simplify-system/axioms.out`. Report: every theorem with
its final statement, deviations, library additions, the route taken for item
1, what was hard. No git writes.

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as proposed; its exact
statements are the deliverables. **Where this section and the text above
differ, this section wins.**

1. **Binders (point 1).** Items 4 and 5 take `{constraints : List PolyConstraint}`.
2. **Item 5 (point 2).** The filter is the term `runPhaseOne` uses: it occurs
   after `unfold runPhaseOne; dsimp only` or `simp only [runPhaseOne]`, not
   after `unfold` alone. Say so in the theorem's doc comment.
3. **Route (point 3).** "How" is replaced by the review's route: item 1 as two
   implications; `SummaryOf`, `SummariesInv`, `summariesInv_step`,
   `summariesInv_summaries`; `of_mem_emitted`; `exists_firstOccurrence_mem`;
   `RelationKind.Rel` with `holds_iff_rel`, `RelationKind.rel_of_eq`,
   `RelationKind.eq_of_rel_of_rel`. Nothing about `firstKindCount`,
   `repeatsFirstKind`, or the `getD` default is to be proved. A different
   route is still allowed if cleaner; say so in the report.
4. **Pieces (point 4).** `evalLinear_eq_of_constraintKey_eq` is proved from
   `evalLinear_eq_sum`, not by unfolding `evalLinear`. `mem_mapAccumL_snd` is
   the expected addition to `Proofs/MapLemmas.lean`, in the `mapAccumL`
   section.
5. **Item 2 (point 5).** The equality `c.lhs = c'.lhs` is equality of maps and
   stays in that form. Add the corollary `mem_lhs_of_mem_variableConstraints`.
   Out of scope: `mem_collectAllVars` (`proof/transforms` proves it).
6. **Item 6 (point 7)** is kept, with the note "no known consumer; kept
   because its proof is three lines".
7. **Shared files (point 8).** This branch shares `Linear.lean` and
   `Proofs/MapLemmas.lean` with `proof/simplex-pivot`. Add
   `import Linear.Simplex.Proofs.SimplifySystem` to `Linear.lean`. In
   `MapLemmas.lean` add only the one lemma in the `mapAccumL` section and do
   not edit the contents list in the header (the orchestrator merges that).

The reviewer's `scratch/Prove.lean` proves items 1 to 6 and the corollaries in
loose style; start from it.
