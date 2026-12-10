Reviewed commit: 5254641

# Review, round 1: `proof/fuel`

**Verdict: approve.**

No finding blocks the merge. There is one lemma I would add (finding 1) and
two small notes (findings 2 and 3); all three are optional.

Evidence: `review-scratch/Usability.lean`, compiled against the head commit
after `nix develop -c lake build` (26 jobs, no warnings). It gives exit 0 and
no warnings, uses the library only, and has no `sorry`.

## What was checked and holds

**Statements.**

- All 51 agreed deliverables are present by name: the 25 of
  `ExceptLemmas.lean`, `mapAccumLM_eq_ok_of_forall` in `MapLemmas.lean`, and
  in `Fuel.lean` the six `Refines` lemmas, `mapM_refines`, the eight
  `f_refines`, `impossible_persists`, the four `solve` theorems and the six
  `simplexPivot` equations. The eight `f_eq_ok_of_le` are item 2 with names
  given.
- I read every statement against round 1 of the plan review. None is weaker.
- `solve_fuelMonotone : FuelMonotone solve` is the real definition:
  `Fuel.lean` imports `SpecTermination.lean`, and
  `⟨sound, term, solve_fuelMonotone⟩ : Correct solve` typechecks in the
  scratch.
- `only_error_is_outOfFuel` has `Terminates solve` as its only hypothesis
  besides the error equation (`#check` output in the scratch run). The plan's
  form `Terminates solve → ∀ fuel dm objs cs e, … → e = .outOfFuel` is
  closed by it in one term.

**The report's deviations**, each checked:

| Deviation | Verdict |
|---|---|
| Implicit binders in `f_refines`, `f_eq_ok_of_le`, `impossible_persists`, `solve_eq_some_iff`, `only_error_is_outOfFuel` | Same statements. Every implicit argument is fixed by `hle` or the hypothesis; `rw [solve_eq_some_iff] at h` works with nothing supplied. |
| Universes: list element type in its own universe; `δ : Type x`; `mapAccumLM_eq_ok_of_forall` in the section's variables | Strictly more general. Round 2 allowed the last. |
| Names `<f>_eq_ok_of_le`; `simplexPivot_succ_of_missing`/`_of_optimal` | Fine; the second pair are the review's names. |
| `Refines.trans`, two `example`s, one header clause in `MapLemmas.lean` | Harmless. Keep. |
| `scratch/PlanReview.lean` no longer compiles (duplicate declaration) | Expected: the lemma now lives in `MapLemmas.lean`. The file is a record of the plan review; leave it. |

**No cheating.**

- `git diff --name-only proof/linear-expr...HEAD` outside
  `docs/process/proof-fuel/` lists exactly `Linear.lean`,
  `Proofs/ExceptLemmas.lean`, `Proofs/Fuel.lean`, `Proofs/MapLemmas.lean`.
  The `MapLemmas.lean` diff is the one lemma and one header clause.
- Whole-word grep for `sorry|axiom|native_decide|unsafe|partial|admit|implemented_by|extern|opaque`
  in the two new files and `Linear.lean`: no hits. None in the added lines of
  `MapLemmas.lean`.
- Axioms, my sample of nine (`solve_fuelMonotone`, `only_error_is_outOfFuel`,
  `twoPhaseSimplex_refines`, `simplexPivot_succ`, `twoPhaseSimplex_ok_unique`,
  `bind_eq_error`, `exists_of_mapM_eq_error`, `foldlM_eq_ok_of_forall`,
  `mapAccumLM_eq_ok_of_forall`): at most `propext`, `Classical.choice`,
  `Quot.sound`. `axioms.out` (63 lines) has nothing else.

**Usability**, the three consumers of the brief:

- `runPhaseOne … = .ok (some fs)` taken apart
  (`runPhaseOne_artificialVars_lt_objectiveVar`): `unfold`, `dsimp only`,
  `bind_eq_ok.mp` three times, `split`, and the leaves close with
  `throw_ne_ok`, `simp at h` or `simpa using h`. Nothing awkward.
- A state invariant through `removeArtificialBasics`
  (`removeArtificialBasics_keys`: no key is gained except non-artificial
  ones): `bind_eq_ok.mp`, `pure_eq_ok.mp`, then one call of
  `foldlM_eq_ok_induction`. Nothing awkward.
- A fact about every `r ∈ result.objectiveResults` from `solve`
  (`solve_objectiveResult`): `solve_eq_some_iff`, two `bind_eq_ok.mp`, then
  `exists_of_mem_of_mapM_eq_ok` gives the pair and the run of phase two that
  produced `r`. Nothing awkward.

## Findings

### 1. Suggestion: add the per-element form of the `foldlM` invariant

Severity: low (an addition; nothing is wrong).

The property `removeArtificialBasics` exists for is "afterwards no artificial
variable is basic". Each step reaches it for its own element and every later
step keeps it. That is not an invariant of the state alone, so
`foldlM_eq_ok_induction` does not apply; the docstring of `foldlM_cons_eq_ok`
says so and sends the reader to a hand induction. I wrote both versions in
the scratch:

- by hand (`removeArtificialBasics_not_mem_byHand`): 17 lines of proof, with
  the statement generalised to `a ∈ avs ∨ a ∉ d` so the induction goes
  through;
- with the lemma below (`removeArtificialBasics_not_mem`): 4 lines, stated
  directly.

Any later fold with a "do something to each element" purpose will meet the
same generalisation. Proposed, for the `FoldlM` section of
`ExceptLemmas.lean`, after `foldlM_eq_ok_induction` (proved in the scratch as
`foldlM_eq_ok_forall_mem` with all types in `Type`; use the section's
variables):

```lean
/-- A goal per element through a successful `foldlM`: if the step on `x`
reaches `Q x`, and every step keeps `Q y` for every `y`, then the result
satisfies `Q x` for every `x` of the list. For a fold that does something to
each element, such as `removeArtificialBasics` taking each artificial variable
out of the basis. -/
theorem foldlM_eq_ok_forall_mem {f : β → α → Except ε β} (Q : α → β → Prop) {xs : List α}
    {b r : β} (h : xs.foldlM f b = .ok r)
    (hreach : ∀ b x b', x ∈ xs → f b x = .ok b' → Q x b')
    (hkeep : ∀ b x b' y, x ∈ xs → y ∈ xs → Q y b → f b x = .ok b' → Q y b') :
    ∀ x ∈ xs, Q x r
```

If it is added, the last sentence of the `foldlM_cons_eq_ok` docstring should
point to it.

### 2. Note: the four `simp` lemmas decide a leaf in one orientation only

Severity: nit. No change asked.

`pure_eq_ok` and the other three match `pure a = .ok b`, not
`.ok b = pure a`. In the scratch, `simp [h, h', eq_comm]` on a `pivot` leaf
turned the equation round and then could not close it; `fail_if_success simp`
on `(.ok b : Except _ _) = pure a` confirms. The goals that `unfold` and
`split` produce are always in the supported orientation, so this only bites a
proof that passes `eq_comm` to `simp`. The set itself is right: four lemmas,
no hypotheses, and `pure_eq`/`throw_eq` correctly left out. If a sentence is
wanted, add to the conventions of `ExceptLemmas.lean`: "Do not give `simp`
`eq_comm` at such a leaf: the four lemmas match `pure _ = .ok _`, not the
reverse."

### 3. Note: `impossible_persists`

Severity: nit. The report asks whether to rename it.

It is the one theorem of its section not named after its function. I would
rename it to `twoPhaseSimplex_eq_impossible_of_le`, to match
`twoPhaseSimplex_eq_ok_of_le` beside it; nothing depends on the name yet. The
plan names it `impossible_persists`, so this is the orchestrator's call.

## Quality, briefly

- The two new modules contain no `simp` call; proofs are `cases`, `rw` with
  named lemmas and `dsimp only` with no lemma list. That is as robust as these
  can be.
- `simplexPivot_refines` now rewrites with `simplexPivot_zero`/`_succ` and
  does not unfold the definition, so the fuel equations are exercised by the
  main induction.
- Every theorem has a doc comment that says what it is for. The file headers
  state the naming conventions and they are followed.
- Not re-run by me: the clean-directory build and `lake build Test`. I ran
  the default target on the existing build directory only.
