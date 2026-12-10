# Plan review, round 1: `proof/transforms`

**Verdict: changes needed.**

No statement of the plan is wrong and none has to be proved again. The
definitions are right, `FeasibleNonneg` included. The changes are additions
and moves: the interface file lacks the lemmas that connect it to what the
phases prove, and a few lemmas sit in the wrong file for the branches that
share them. I proved every statement I propose.

| # | Kind | Point |
|---|---|---|
| 1 | must | `FeasibleNonneg` is the right definition, but `Nonneg.lean` needs four more lemmas to meet "non-negative everywhere" |
| 2 | should | `PhaseSpec` hides no transform fact, but it makes the phases do interface work; ask the phases for a plainer shape |
| 3 | should | `Sound`: five fields are met exactly; `objectives` needs one more lemma, and `postprocess_optimal` is awkward to apply |
| 4 | none | Evidence: adequate. My own inputs and a wider random check found nothing |
| 5 | should | Shared files: one lemma is out of the phases' reach, three need not be shared, the `MapLemmas` section is not named |
| 6 | none | The definitions `decode`, `FreshFor`, `GenInv`, `Block`: no change, one doc sentence |
| 7 | none | Rules and size estimate: agreed |
| 8 | minor | The six open questions: agreed with the provisional answers, with consequences for the plan's text |

## Evidence

All in `docs/process/proof-transforms/review-scratch/`. Run from the worktree
root with `nix develop -c lake env lean <file>`.

| File | Contents | Result |
|---|---|---|
| `*.rerun.out` | the planner's four scratch files compiled again after `nix develop -c lake build` | all exit 0, no error or warning; `Transforms`, `EdgeCases` and `Fuzz` outputs identical to the planner's `.out` files |
| `Bridge.lean` | the lemmas of point 1 against the plan's three definitions; `PhaseShape` of point 2 and `phaseSpec_of_phaseShape` | no errors, no warnings; standard axioms |
| `TransformsPlus.lean` | `scratch/Transforms.lean` unchanged, plus a Part 7: the same lemmas on the real definitions, `sound_of_phaseShape`, the statements of point 3, `le_max?_getD` of point 5, a `simp?` probe of two `Block` lemmas | no errors, no warnings; standard axioms |
| `Inputs.lean` | 25 problems with the answer worked out by hand (point 4) | 25 of 25 `ok` |
| `Fuzz2.lean` | 20000 random problems, wider than `Fuzz.lean`, with two oracles of my own (point 4) | no failure; controls fail 253, 1225 and 351 times in 2000 |

I also compared the plan with the scratch file mechanically: the
declarations in the plan's Lean blocks (92 by my count) are in
`scratch/Transforms.lean` word for word.

Nothing tracked was edited and no git write was made.

Not checked: the proofs' style; problems with more than five variables. The
phase statements of point 2 are not proved by anyone yet: phase one's are in
that shape in its planner's scratch, phase two's are my reading of
`optimizeFeasibleSystem` and `displayResults`.

## 1. The interface: keep `FeasibleNonneg`, add the bridge (must)

**The definition is right.** Three reasons, each checked.

- "Non-negative everywhere" is false for the map phase two returns. The map
  holds the row of `fs.objectiveVar` (`TwoPhase.lean:399-405`), whose value is
  the objective value.
- The objective list has to be a parameter. With an objective-only variable
  `x3 ≥ 0` and `max -x3`, the solver answers 0. Against competitors that are
  non-negative only on the constraints' variables that answer is not optimal
  (`x3 = -1` gives 1).
- It is `Feasible` with every mentioned domain `nonNegative`
  (`feasible_iff_feasibleNonneg`), so the transformed problem is an instance
  of the spec's own notion.

**What the phases deliver is the other form.** `Dict.FeasiblePoint z d x`
(`lean-simplex-pivot/.../Feasible.lean:106`) is `d.Sat x ∧ ∀ var, var ≠ z → 0 ≤ x var`.
The phase-one planner's predicate is
`NonnegSolution cs y := (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y`
(`lean-phase-one/docs/process/proof-phase-one/scratch/All.lean:21`).

**How the two meet.** There are two directions, and the plan covers half of
one.

| Direction | Where it occurs | What is needed | In the plan |
|---|---|---|---|
| A point the phases produce, used as a `FeasibleNonneg` point | phase one's witness; the witnesses of "unbounded" | non-negative everywhere gives `FeasibleNonneg` | `feasibleNonneg_of_nonneg` |
| The same, for the map phase two reports | "optimal" | the map is non-negative everywhere except at `fs.objectiveVar`, and the transformed problem does not mention that id | missing |
| A `FeasibleNonneg` point handed to the phases | the competitors in "optimal"; the point in "infeasible" | set the point to 0 off the mentioned variables: it becomes non-negative everywhere, still satisfies the constraints, and no objective of the list changes value | missing |

The second row is the case the plan gives as the reason for its design
(`plan.md:198-201`), and `feasibleNonneg_of_nonneg` (`plan.md:317`) does not
apply to it. The id fact it needs is available: `objectiveVar` is above every
reserved id and every constraint key (`TwoPhase.lean:309-320`), and
`twoPhaseSimplex` reserves the keys of the transformed objectives
(`TwoPhase.lean:701-708`).

The third row is already being proved on the other side: the phase-one scratch
has `exists_nonnegSolution_of_nonneg_on` (`All.lean:34`), written "for the
transforms branch's `FeasibleNonneg`". It is a fact about `FeasibleNonneg` and
`Mentions` only, so it belongs with them.

**Change to the plan.** Add to item 2 (`Proofs/Nonneg.lean`):

```lean
/-- From "on the mentioned variables" to "everywhere": set the point to 0 off
the mentioned variables. -/
theorem FeasibleNonneg.exists_nonneg {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (h : FeasibleNonneg objs cs y) :
    ∃ y', (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var

/-- From "everywhere but `z`" to "on the mentioned variables": the map a phase
reports also holds the objective variable `z`, which the problem does not
mention. -/
theorem feasibleNonneg_of_nonneg_of_ne {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} {z : Var} (hz : ¬ Mentions objs cs z)
    (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var) : FeasibleNonneg objs cs y

/-- Optimal: it is enough to beat the competitors that are non-negative at
every variable. -/
theorem isOptimalNonneg_of_forall_nonneg {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {y : Assignment} {obj : ObjectiveFunction} (hobj : obj ∈ objs)
    (hy : FeasibleNonneg objs cs y)
    (hbest : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → (∀ c ∈ cs, c.Holds y') → obj.NoWorse y y') :
    IsOptimalNonneg objs cs obj y

/-- Unbounded: witnesses that are non-negative at every variable will do. -/
theorem isUnboundedNonneg_of_forall_exists_nonneg {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {obj : ObjectiveFunction}
    (h : ∀ bound, ∃ y : Assignment, (∀ var, 0 ≤ y var) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound) :
    IsUnboundedNonneg objs cs obj
```

All four are proved in `Bridge.lean` and again in `TransformsPlus.lean`, 30
lines together. The first uses `classical` for `if Mentions objs cs var`; the
file needs no new import for it. `hobj` in the third is needed: an objective
outside the list may read a variable that was set to 0.

**Where the rest of the bridge belongs.** The part that knows dictionaries
(a solution of the constraints extends by slack values to a `FeasiblePoint`;
a `FeasiblePoint` restricts to a solution) is the phases'. The phase-one
scratch has it as `FeasibleSystem.Represents.extend` and `.restrict`
(`All.lean:298-312`), stated with `NonnegSolution`. Nothing of it belongs
here.

## 2. `PhaseSpec` (should)

**Nothing of the transforms is smuggled in.** `PhaseSpec` does not mention
`preprocess`, `decode` or the domain map. The argument about junk keys in the
result map stays on this side: `assignmentOf_unapplyTransformsToVarMap` and
`postprocess_optimal` hold for every map. No theorem of this branch needs the
reserved set, `fixedVars` included.

**It does put interface work on the phases.** Two places:

- `PhaseSpec.none` concludes `¬ FeasibleNonneg [] cs y`. To prove it from a
  dictionary argument, phase one must do the zero extension of point 1.
- `PhaseSpec.optimal` and `.unbounded` conclude `IsOptimalNonneg objs cs obj`
  for a list `objs`. `optimizeFeasibleSystem` takes one objective and never
  sees the list.

**A plainer shape gives `PhaseSpec`.** `PhaseShape` in `Bridge.lean` asks the
phases for statements with no `Mentions`, no `FeasibleNonneg` and one
objective at a time:

| Field | Statement |
|---|---|
| `none` | no `y` with `∀ v, 0 ≤ y v` satisfies `cs` |
| `feasible` | some `y` with `∀ v, 0 ≤ y v` satisfies `cs` |
| `fresh` | a reserved id or a key of `cs` is not `fs.objectiveVar` |
| `optimal` | `assignmentOf m` satisfies `cs`, is `≥ 0` at every `v ≠ fs.objectiveVar`, and is `NoWorse` than every `y` with `∀ v, 0 ≤ y v` that satisfies `cs`; for an objective whose keys are reserved |
| `unbounded` | for every bound, some `y` with `∀ v, 0 ≤ y v` satisfies `cs` and `Beats` it |

`phaseSpec_of_phaseShape : PhaseShape Good → PhaseSpec Good` is proved with
the four lemmas of point 1, and `sound_of_phaseShape` gives
`Sound (solve fuel)` from it (`TransformsPlus.lean`, Part 7). The first two
fields and `fresh` are what the phase-one scratch already states.

**Change.** In "Intention" (`plan.md:23-25`) and in the first design decision
(`plan.md:195-205`), replace "what the phases must prove is stated as these
three definitions" by: the phases state their results with "non-negative at
every variable"; the assembly reaches the three definitions with the lemmas of
item 2. In `plan.md:203-205`, drop the sentence about `feasibleNonneg_of_nonneg`
and `FeasibleNonneg.of_objs` covering the phase theorems, or correct it to the
table of point 1. `FeasibleNonneg.of_objs` then has no consumer; it may stay.

A consequence for the orchestrator: the phase branches need not import
`Nonneg.lean`, so it does not have to exist on their branch line before the
assembly. `proof/phase-one` sits on `proof/simplex-pivot`, which does not
contain this branch.

## 3. The transport theorems against `Sound` (should)

| Field of `Sound` | From this plan | Exact? |
|---|---|---|
| `infeasible` | `not_feasible_of_preprocess` | yes |
| `feasible` | `feasible_decode` | yes |
| `optimal` | `postprocess_optimal` | yes |
| `keys` | `postprocess_optimal` | yes |
| `unbounded` | `isUnbounded_of_preprocess`, `postprocess_unbounded` | yes |
| `objectives` | `preprocess_eq`, then unfolding `transformObjectives` | no theorem |

Two additions to item 8.

**`objectives`.** Part 6 gets `tObjs.length = objs.length` by
`simp [transformObjectives]` (`scratch/Transforms.lean:1425-1432`). The plan
lists `transformObjectives` as auxiliary, free to be adjusted. Add:

```lean
theorem length_of_preprocess {allVars : TreeSet Var} {objs : List ObjectiveFunction}
    {dm : VarDomainMap} {cs : List PolyConstraint} {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) : tObjs.length = objs.length
```

**`postprocess_optimal`.** Its conclusion is
`∃ m', postprocess … (.optimal m) = .optimal m' ∧ …` (`plan.md:769-774`). The
assembly already has the equation, so Part 6 takes the `∃` apart and
identifies the two maps, five lines, twice
(`scratch/Transforms.lean:1445-1452`, `1466-1473`). State the equation as a
hypothesis, in place of the `∃` form or next to it:

```lean
theorem postprocess_eq_optimal
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m m' : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m))
    (hpost : postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m') :
    IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var
```

Both are proved in `TransformsPlus.lean`, three lines each.

## 4. Adequacy of the evidence (none)

The transforms' half of "no wrong answer" is a proof, not a test. The tests
matter for the link to the phases and as a check that the statements say what
is meant. They are adequate.

- **The planner's edge cases.** I worked out the 26 answers of
  `EdgeCases.out` by hand: all right.
- **The planner's fuzz.** Its limits: at most three variables, integer bounds,
  and the `interface` check tests the feasibility half of `PhaseSpec.optimal`
  only. The `differential` check covers the optimal values.
- **My inputs** (`Inputs.lean`), each with the answer worked out by hand, all
  25 right:

  | Group | Cases |
  |---|---|
  | An id both fixed and in a constant constraint | 11: tautologies and contradictions before and after the `fix`; a row that the `fix` turns into a constant constraint with a key left (`0·x2 ≤ 0`), with `x2` free and with `x2 ∈ [1, 3]`; two fixed variables that make up a whole row; a negative fixed value in a `geq` row |
  | A variable only an objective mentions, with an empty domain | 8: with and without a shift; only the second objective mentions it; no constraint at all; non-empty domains for contrast |
  | Many transforms, fresh ids interleaved | 3: six variables with all seven block shapes but one; the same with ids spread out, reversed and id 0 in use; five free variables in a chain |
  | Domain entries on ids above every mentioned id | 3: entries (fixed, empty, shifted) on exactly the ids handed out as fresh; an entry far above; only id 0 mentioned |

- **A wider random check** (`Fuzz2.lean`): 20000 problems with 1 to 5
  variables, ids with gaps, half-integer bounds, up to 4 constraints and 3
  objectives, and domain entries on the four ids above the largest mentioned
  one (16819 problems have an entry on an id that is handed out as fresh).
  21045 shifts, 16276 splits, 2682 fixes, 30042 bound rows. Three checks, no
  failure:

  | Check | Meaning |
  |---|---|
  | `point` | each optimal answer is feasible for the caller's problem, keys mentioned |
  | `translate` | the problem after `x = x' + k` (`k` the lower bound where there is one) gets the same answer, values moved by `Σ coeff * k`. The translated problem is solved with no `shift`, so the two runs use different transforms |
  | `byHand` | every variable written `p - n` and every bound a row: same answer, no transform generated |

  `translate` is an oracle the planner did not have.

No change to the plan.

## 5. The shared library files (should)

Other branches have already added to both files (`proof/simplex-pivot` and
`proof/simplify-system`: one lemma in `LinearExpr.lean`; a lemma, a new
section and "Contents" lines in `MapLemmas.lean`). Four changes keep this
branch's additions few and findable.

**a. `mem_collectAllVars` is out of the phases' reach.** The plan puts it in
`Proofs/Transforms.lean` and says the phases use it for `collectAllVars []`
(`plan.md:331-337`). The phase-one scratch proves its instance inline, with
the content of `lt_max?_getD_succ` after it (`le_maxVar`, `All.lean:1608-1624`).
Move `mem_collectAllVars` to `Proofs/Nonneg.lean`, which then imports
`Solver/TwoPhase` as well as `LinearExpr`; correct the "Files" row
(`plan.md:52`).

**b. State the bound on a set's elements with `≤`.** Phase one needs
`w ≤ s.max?.getD 0`; this branch needs `w < s.max?.getD 0 + 1`. Replace
`lt_max?_getD_succ` (`plan.md:291`) by

```lean
theorem le_max?_getD (s : TreeSet Var) {w : Var} (hw : w ∈ s) : w ≤ s.max?.getD 0
```

and use `Nat.lt_succ_of_le` at the three call sites
(`TransformsPlus.lean` has it).

**c. `MapLemmas.lean`: name the section, and leave `mem_zip_map` out.** The
file is "one section per stand-in". Put `le_max?_getD` and
`nodup_toList_treeSet` in one new section, "Sets of variables: `max?` and
`toList`", after "`keysSet` and `unions`", with one bullet in the "Contents"
list. `mem_zip_map` is about core `List.zip`, has one use
(`of_mem_zip_preprocess`) and no other branch asks for it: keep it in
`Proofs/Preprocess.lean`.

**d. `LinearExpr.lean`: four lemmas, not seven.** `holds_iff_of_sub_eq`,
`holds_congr`, `noWorse_iff` and `beats_iff` are about one constraint or one
objective and belong in the new last section. `value_congr_of_mentions`,
`feasible_congr` and `isOptimal_congr` are about a whole problem and
`Mentions`; only `Nonneg.lean` and `Preprocess.lean` use them. Put them in
`Proofs/Nonneg.lean`. Add one bullet to the "Contents" list of
`LinearExpr.lean` for the new section.

For the orchestrator: `holds_congr` (`plan.md:259`) and the phase-one
scratch's `PolyConstraint.holds_congr` (`All.lean:25`) are the same lemma
under two names, one with explicit and one with implicit arguments. Whichever
branch lands second should use the first one's.

## 6. The other definitions (none)

- **`decode`.** Says what its comment says. The order is that of
  `unapplyTransformsToVarMap`. It leaves the fresh ids at their values, where
  the solver erases them; every statement is restricted to mentioned
  variables, so no consumer sees the difference. The assembly meets `decode`
  only as the witness of `Sound.feasible`.
- **`FreshFor`.** Not vacuous: every list `preprocess` builds satisfies it
  (`GenInv.fresh`), and the value lemmas fail without it
  (`EdgeCases.lean:149-151`). Not over-strong: it does not ask
  `shiftedVar ≠ origVar`, which no proof needs.
- **`GenInv`.** Holds for every input (`genInv_preprocess` has no hypothesis
  beyond the equation), and its two conditional fields, `contains` and
  `exists_decode_eq`, are discharged in `feasible_decode` and
  `exists_feasibleNonneg_decode_eq` with nothing left over. The restriction
  `w ∈ vs ∨ b0 ≤ w` is needed and is explained.
- **`Block`.** A relation, not a function of the domain: `[0, 0]` has the
  shapes `fix 0`, `upper 0` and `shiftUpper 0 0`. Every `Block` lemma holds
  for all of them, so nothing is wrong. Add one sentence to the doc comment:
  a domain can have more than one shape, and `block_getTransform` gives the
  one the code picks.

## 7. Rules and size (none)

The rules are those of the other proof branches and need no change.

The estimate (1700 to 2100 lines in the new files) is credible. Parts 0 to 5
have about 85 bare `simp` and `simpa` calls, 47 of them in the ten `Block`
lemmas. I ran `simp?`
on two of those (`TransformsPlus.lean`, section `Probe`): each of the seven
cases gets a `simp only` list of 2 to 10 lemmas, and the lists differ by case.
So the conversion is per case and mechanical, as the planner says. Points 1,
3 and 5 add about 60 lines.

## 8. The six open questions (minor)

| # | Provisional answer | Review |
|---|---|---|
| 1 | settled by point 1 | Keep `FeasibleNonneg` as defined. Add the four lemmas of point 1. The phases state their theorems with "non-negative at every variable" (point 2) |
| 2 | no exact "iff" | Agreed. Nothing in Part 6 uses `mentions_of_mentions_preprocess` or `lowerBound_of_mentions_preprocess`; the phases get their id facts from the reserved set. Keep the two as they are |
| 3 | no counterexample theorems | Agreed. The main theorems have no hypothesis one could drop: only the `preprocess` equation |
| 4 | item 9 skipped | Agreed. Delete item 9 (`plan.md:788-797`) and its mentions (`plan.md:43-44`, "Report") so the implementor does not weigh it |
| 5 | Part 6 goes to the assembly branch | Agreed. The assembly should assume the shape of point 2, not `PhaseSpec`; `phaseSpec_of_phaseShape` in `review-scratch/Bridge.lean` can be lifted with Part 6. Keep the planner's note on the `whnf` timeout with it |
| 6 | keep `Nonneg.lean` separate | Agreed, for a different reason: it is the file the assembly reads to see how the phases' statements and the transforms' meet. With point 2 the phase branches do not need it. With point 5 it also holds `mem_collectAllVars` and the three problem-level congruences |

## Changes to the plan, in one list

1. Item 2: add `FeasibleNonneg.exists_nonneg`, `feasibleNonneg_of_nonneg_of_ne`,
   `isOptimalNonneg_of_forall_nonneg`, `isUnboundedNonneg_of_forall_exists_nonneg`
   (point 1).
2. "Intention" and the first design decision: the phases prove the
   "everywhere" form; the lemmas of item 2 carry it over (point 2).
3. Item 8: add `length_of_preprocess`; state `postprocess_optimal` with the
   equation as a hypothesis (point 3).
4. Move `mem_collectAllVars`, `value_congr_of_mentions`, `feasible_congr`,
   `isOptimal_congr` to `Nonneg.lean`; `mem_zip_map` to `Preprocess.lean`;
   replace `lt_max?_getD_succ` by `le_max?_getD`; name the `MapLemmas`
   section; update the "Files" table and both "Contents" lists (point 5).
5. `Block`: one doc sentence (point 6).
6. Delete item 9 (point 8).
