# Plan review, round 1: phase two and the soundness assembly

**Verdict: changes needed.** They are small. The mathematics and the final
theorem stand; point 1 (the plan's base has moved) and point 5 (one hypothesis
of the phase-two theorems is narrower than the proof needs) change plan text.
Points 6 and 7 are minor. Points 2, 3, 4 and 8 ask for no change.

The scratch compiles as the planner's report says: the three commands give the
eight `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`.
I did not re-prove anything.

My files are in `docs/process/proof-sound/review-scratch/` here and in
`docs/process/proof-sound-check/` of the phase-one worktree. No tracked file
was edited and no git write was made. I ran the planner's `make_prelude.py`
and `assemble.py`, as the brief asks; they rewrite `scratch/Prelude.lean.in`
and `scratch/All.lean` with the same 1971 and 2895 lines.

**The phase-one worktree moved during the review.** It was at bab42c3 with
`Proofs/PhaseOne.lean` untracked when I started and is at 969ac82 ("prove
phase one gives true answers") now, with that file committed. Point 1 covers
both states.

## 1. The final theorem is the right one, and phase one as committed is enough

**What `solve_sound` is.** In `review-scratch/Check.lean` (the planner's
`All.lean` with my commands appended; output `Check.out`):

- `#check (solve_sound : ∀ fuel : Nat, Linear.Simplex.Sound (Linear.Simplex.solve fuel))`
  is accepted, and `#check @solve_sound` prints
  `∀ (fuel : Nat), Sound (solve fuel)`: no hypothesis.
- `#print axioms solve_sound`: the three standard axioms.
- `#review_closure solve_sound` walks the kernel terms. 8275 constants; the
  only axioms are the three; no local `opaque`. `Sound`, `Feasible`,
  `IsOptimal` and the rest of the spec come from module `Linear.Simplex.Spec`,
  `solve` and `twoPhaseSimplex` from `Linear.Simplex.Solver.TwoPhase`. Of the
  224 constants declared in the scratch file itself, 180 are in the prelude
  (124 named declarations, all listed in `Check.out`), 3 in the `PhaseOneLib`
  part, 23 in the phase-two part and 18 in the assembly. The only local
  definitions on the path are phase one's (`NonnegSolution`, `Represents`,
  `phaseOneStart`, `phaseOneFinish`, `IsPhaseOneStart` and thirteen proof
  helpers); this branch adds none.

**What is taken from the prelude.** `#review_interface` lists every constant
that a declaration of the three new parts uses directly and that is declared
in the prelude or the `PhaseOneLib` part. It is the plan's list exactly:

| Name | Used by |
|---|---|
| `NonnegSolution` (def) | phase two, assembly |
| `FeasibleSystem.Represents` (structure) and its fields `feasible`, `coeff_objective_eq_zero`, `fresh`, `extend`, `restrict` | phase two; `fresh` also the assembly |
| `FeasibleSystem.Represents.exists_nonnegSolution` | assembly |
| `Dict.sat_insert_iff`, `Dict.sat_erase_iff`, `DictValue.value_update_of_coeff_eq_zero`, `Dict.Feasible.insert_objective`, `mem_ofList_iff` | phase two |
| `findFeasibleSolutionReserving_none` | assembly |
| `findFeasibleSolutionReserving_some` | assembly, termination |
| `findFeasibleSolutionReserving_error`, `exists_dict_findFeasibleSolutionReserving_ok` | termination |

`artificial_not_mem` and `artificial_not_key` are not used, as the plan says.
The planner's `reliance.py` works on text; this agrees with it on kernel terms.

**Against what is committed on `proof/phase-one`.**

- `docs/process/proof-sound-check/Interface.lean` (phase-one worktree,
  `import Linear` at 969ac82) states each of the 17 names in the prelude's
  form and closes it with the library's declaration: `NonnegSolution` by
  `rfl`, `Represents` built from exactly the prelude's seven fields, each of
  the five fields read, the six lemmas, the four theorems. No output: every
  one is committed in the form the scratch assumes.
- `docs/process/proof-sound-check/FromFourFiles.lean` imports
  `PhaseOneFinish` and `PhaseOneStart` only (through them `PhaseOneDefs`,
  `PhaseOneRows`, `SimplifySystem`), not `PhaseOne.lean`, and proves the four
  theorems under the plan's names and in the plan's forms. It compiles; four
  `#print axioms` lines, standard axioms. So yes: the four were derivable
  from the four files as they stood at bab42c3, in about 70 lines, from
  `phaseOneStart_ok`, `phaseOneStart_spec`, `runPhaseOne_eq`,
  `phaseOneFinish_none`, `_some`, `_error`,
  `IsPhaseOneStart.feasible_phase1System` and
  `not_holds_of_contradictingConstantConstraints_ne_nil`. My derivation is
  necessarily close to the implementor's file, which I had read.

**The whole branch on the real libraries.** I made a throwaway copy outside
the repositories: this worktree at c3f0752 with the phase-one files of
969ac82 laid over it. It builds (52 jobs, no warning).
`review-scratch/OnMerged.lean` is the planner's three parts, unchanged, with
no prelude and no `PhaseOneLib` part, compiled there (`OnMerged.out`):

- no error; the eight axiom lines are the same;
- the closure of `solve_sound` has phase one from modules `PhaseOneDefs`,
  `PhaseOneFinish`, `PhaseOneRows`, `PhaseOneStart`, `PhaseOne`, and the
  only constants declared in the file are 32 theorems of this branch.

I also wrote the three parts as `Proofs/PhaseTwo.lean`, `Sound.lean`,
`Termination.lean` in that copy with the imports the plan gives; all three
build. `PhaseTwo.lean` needs exactly `PhaseOneDefs` and `SimplexPivot`
(`review-scratch/PhaseTwoImports.lean`).

So the stop condition under "Staging" does not fire, and what the plan lists
under "Not done" (compiling against the finished phase-one library) is done.

**All 46 Lean blocks of the plan are verbatim in `All.lean`** at the line
numbers given (my script; the one difference is the `where` after
`solve_sound`), and all 42 theorems of the three parts are in the plan.

**Change to the plan.** Phase one is no longer "not written yet":

- Header: replace "Commits 1 and 2 of the staging need only phase-one commit
  576da6f ...; commits 3 and 4 need the finished `Proofs/PhaseOne.lean`" with
  "It needs `proof/transforms` (c3f0752) and `proof/phase-one` (969ac82)
  underneath. Both exist."
- "What is used", "From phase one": replace "From `Proofs/PhaseOne.lean`,
  which is not written yet" with "From `Proofs/PhaseOne.lean` (969ac82)", and
  add "checked: `docs/process/proof-sound-check/Interface.lean` in the
  phase-one worktree".
- "Staging": delete the two bullets about waiting; all four commits can be
  written in order on the merged base. Keep the stop condition as "if the
  base differs from 969ac82 in one of the four statements".
- "What is proved in scratch", last paragraph: replace with "The three parts
  also compile unchanged on the merged libraries:
  `review-scratch/OnMerged.lean`."
- The scratch source for the implementor is then the three `.lean.in` parts;
  the prelude and `PhaseOneLib.lean.in` are not needed.

## 2. The termination interface: the hypothesis is true and is the right statement

No change.

**It is true.** The hypothesis is Bland's theorem for the textbook object.
`Dict.Feasible z d` is `WellFormed` (no row has a nonzero coefficient at a
basic variable) and non-negative constants off the row of `z`; with `z ∈ d`
that is a feasible dictionary with its objective row. The port's rule is
Bland's: the least key of the objective row with a positive coefficient
enters; the least basic variable among the rows of least ratio leaves
(`minimumBy` on `(ratio, var)` under the lexicographic strict order), over
rows other than the row of `z`. I went through the cycle argument with this
solver's conventions and found no gap:

- The entering variable is never basic and never `z`: `WellFormed` gives
  coefficient 0 there, and the selection asks for a positive one.
- The `row.constant ≥ 0` filter of the ratio test is vacuous on a `Feasible`
  dictionary, and `Feasible` is kept by every step (`simplexPivot_step`).
- Every choice reads coefficients (`coeff > 0`, `coeff < 0`), so a key with
  coefficient 0 and an absent key behave alike. The choices therefore depend
  on the dictionary only through its basis and its solutions, and a
  well-formed dictionary is determined by those (`Dict.row_eq_of_sat_iff`).
- `z` is basic throughout and is never fickle; its coefficient in the
  objective row of the other dictionary is 0, so the identity in the
  entering variable's value has the textbook form.
- The objective constant does not decrease in a step and is a function of
  the basis, so a repeated basis forces degenerate steps between; fickle
  variables are then 0, and the tie-break on the least variable gives the
  contradiction.

**`Feasible` is enough; nothing more has to be exported.** The one fact
Bland's argument needs beyond `Feasible` is that the run stays inside a
finite set of bases. That set is computed from `d` itself: the keys of `d`
and the keys of its rows, a finite list for any `TreeMap`, and a pivot
introduces no variable (`mem_pivotEnteringRow`, `mem_substitute`). So no
hypothesis about where the dictionary came from is needed, and
`exists_dict_findFeasibleSolutionReserving_ok` and
`exists_dict_optimizeFeasibleSystem_ok` export the right thing. `z ∈ d` is
needed and is there: without it a run with fuel reports the "impossible"
error.

**Evidence that it is true of this code**, not only of the textbook rule
(`review-scratch/Cycling.lean`, evaluation only): on Chvátal's and Beale's
degenerate dictionaries, on which the largest-coefficient rule cycles,
`simplexPivot` answers with fuel 8 and 7, with the known optima 1 and 5/4.

**It is the natural statement.** It is what `simplexPivot_error` already
takes (`hf : d.Feasible z`, `hz : z ∈ d`), and it is word for word the
theorem the `proof/bland` planner was briefed to prove
(`lean-bland/docs/process/proof-bland/planner-brief.md`):
`simplexPivot_terminates (z) (d) (hf : d.Feasible z) (hz : z ∈ d) : ∃ fuel r, simplexPivot fuel z d = .ok r`.
`OnMerged.lean` ends with an `example` that takes a term of exactly that type
and gives `Correct solve` by
`solve_correct_of_simplexPivot simplexPivot_terminates`. Nothing has to be
adapted on either side. Writing the hypothesis out, not naming it, is right
for the same reason.

Answer to the planner's open question 1: yes.

## 3. The five field theorems, `twoPhaseSimplex_error`, `solve_sound`

No change. Each field of `Sound` is one of the five theorems with
`solve_eq_some_iff` applied, hypotheses in the same order as the field;
nothing is weakened on the way. `twoPhaseSimplex_error` has no hypothesis and
strictly contains `only_error_is_outOfFuel`. `terminates_of_simplexPivot` and
`solve_correct_of_simplexPivot` conclude `Terminates solve` and
`Correct solve` of `SpecTermination.lean` as written.

One thing a reader will look for and not find by name: `Sound.keys` is the
second conjunct of `twoPhaseSimplex_optimal`. See point 6.

## 4. The phase-two statements other than the hypothesis of point 5

No change. `optimizeFeasibleSystem_optimal` says less than "the reported
point is a `NonnegSolution`" on purpose: the reported map holds the objective
value at `fs.objectiveVar`, which may be negative. The statement says so
(`∀ v, v ≠ fs.objectiveVar → 0 ≤ ...`) and so does its doc comment; the
assembly closes the gap with `feasibleNonneg_of_nonneg_of_ne`. That is honest
and is the form the consumer wants. `exists_dict_optimizeFeasibleSystem_ok`
hides a dictionary that could be named, but the uniform shape with phase
one's theorem is what `terminates_of_simplexPivot` uses, and the explicit
form is there as `optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok` with
`feasible_insert_phase2ObjectiveRow`.

## 5. The hypothesis on the objective is narrower than the proof needs

**Change needed.** Eight phase-two statements take

```lean
(hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
```

Every use of it in the scratch is `h.fresh _ (Or.inl (hkeys ..))` (four
sites), and `Represents.fresh` covers `v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs`.
So the proofs go through unchanged for an objective whose keys are reserved
*or are keys of a constraint*, and the committed doc comment of `fresh` says
that is what the field is for ("An objective whose keys are ids of `cs` or of
`reserved` therefore mentions none of them").

It matters for one consumer. Phase one commits `findFeasibleSolution_some :
fs.Represents ∅ cs`. A reader who calls `findFeasibleSolution` and then
`optimizeFeasibleSystem` with an objective over the variables of the
constraints, which is the use `findFeasibleSolution` exists for, gets from
the plan's theorems `hkeys : ∀ v, v ∈ obj.objective → v ∈ ∅`: they apply to
the empty objective only. The four main theorems of phase two look like
theorems about `optimizeFeasibleSystem` and are in fact theorems about its
call from `twoPhaseSimplex`.

**Checked.** `review-scratch/make_hkeys.py` writes `Hkeys.lean`: the three
parts with that hypothesis replaced in the eight statements, four call sites
in the phase-two part reduced from `Or.inl (hkeys ..)` to `hkeys ..`, and two
call sites each in the assembly and the termination part given
`fun v hv => Or.inl (..)`. It compiles on the merged libraries; `solve_sound`
and `solve_correct_of_simplexPivot` keep the standard axioms. The file ends
with the two-step consumer for "optimal" and "unbounded", each one line.

**Exact change.** In `plan.md`, in `objectiveVar_not_mem`,
`feasible_insert_phase2ObjectiveRow`, `of_feasiblePoint_phase2`,
`exists_feasiblePoint_phase2`, `optimizeFeasibleSystem_optimal`,
`_unbounded`, `_error` and `exists_dict_optimizeFeasibleSystem_ok`, replace
the hypothesis by

```lean
(hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs)
```

and reword the design decision "One hypothesis about the objective: its keys
are reserved" to "its keys are reserved or are keys of a constraint: exactly
the ids `Represents.fresh` speaks of". The assembly's lemmas
(`isOptimalNonneg_of_...`, `isUnboundedNonneg_of_...`,
`exists_reserved_twoPhaseSimplex_iff`) keep "reserved": that is what
`twoPhaseSimplex` establishes. Example 6 of `Examples.lean` still shows that
some hypothesis is needed. The doc comment of `objectiveVar_not_mem` becomes
"An objective whose keys are reserved or are keys of a constraint ...".

## 6. Naming (minor; the implementor may decide)

- Orchestrator's answer 5 stands: dot-notation lemmas on `Represents` outside
  `PhaseOneDefs.lean` follow what the phase-one files do
  (`IsPhaseOneStart.*`, `Dict.Feasible.stripRows` in `PhaseOneFinish.lean`).
  No clash: the merged build has all five.
- `FeasibleSystem.Represents.of_feasiblePoint_phase2` is the one name that
  misleads: `Foo.of_bar` reads as "a `Foo` from a `bar`", and this concludes
  that the constraints hold. Suggested: `holds_of_feasiblePoint_phase2`. It
  is not a main theorem.
- `twoPhaseSimplex_optimal` carries two fields. Either split off
  `twoPhaseSimplex_keys` (one line from the same proof) or leave it and keep
  the doc comment "`Sound.optimal` and `Sound.keys`". I would split: the six
  fields then have six names.

## 7. Shared files and staging

- **`Linear.lean` conflicts when the two bases are put together.** Transforms
  and phase one both append import lines at the end; `git merge-file` on the
  three versions reports a conflict there, resolved by keeping both groups.
  `MapLemmas.lean`, the other file both touched, merges cleanly. No
  declaration name clashes: the merged tree builds. This is for the
  orchestrator when it makes the base; the plan's line "three import lines
  after the phase-one lines" should read "after the last import".
- **`foldr_induction` in `LinearExpr.lean`** (orchestrator's answer 4): fine.
  It is general (`σ : Type u`; the file declares `universe u`), it goes in an
  existing named section in the middle of the file, the transforms additions
  are a doc bullet near line 43 and a new section at the end, and phase one
  does not touch the file. The `proof/bland` brief says that branch may add
  to `LinearExpr.lean` too; a lemma placed directly after
  `foldr_eq_add_evalLinear` will not collide with an addition elsewhere.
- **Staging.** Four commits in the order given are right, and each needs only
  what the table says; with point 1 none of them waits. Orchestrator's answer
  2 reduces to "start when the merged base exists".
- **`Fuel.lean`** (answer 3): leave it. The module doc of `Termination.lean`
  points at `only_error_is_outOfFuel`, as planned.
- **The total solver** (answer 6): waits for `proof/bland`; then it is
  `sound_totalByDoubling (solve_correct_of_simplexPivot simplexPivot_terminates)`.

## 8. One small inaccuracy, no action needed

`make_prelude.py`'s docstring says five theorems are primed; the script
primes seven, as the plan says.

## What I did not do

- I did not read every proof of the phase-two part line by line; the kernel
  checked them, and I reviewed statements, doc comments and uses.
- I did not check the plan's "Rules" paragraph (which lemmas may unfold
  which definitions) against the scratch.
- I did not prove the termination hypothesis. Point 2 is an argument on
  paper and two evaluations.
- The merged tree is a scratch copy with `Linear.lean` resolved by hand; the
  orchestrator's real base may order the imports differently.
