# Planner report: `proof/transforms`

## Outcome

- **No wrong answer found.** The port's transforms are right on every input I
  tried, and the scratch proofs say they are right on every input, given sound
  phases.
- **Every statement of `plan.md` is proved** in
  `scratch/Transforms.lean` (Parts 0 to 5): no `sorry`, no errors or warnings,
  standard axioms only (`scratch/Transforms.out`). Scratch style: bare `simp`
  and `grind`.
- **The statements compose.** Part 6 of that file derives `Sound (solve fuel)`
  from this plan's theorems and from phase theorems of an assumed shape
  (`PhaseSpec`).
- The plan's 93 Lean statements were compared mechanically with the compiled
  scratch file: all are verbatim copies.

No tracked file was edited and no git write was made. Everything is under
`docs/process/proof-transforms/` (untracked); builds wrote to `.lake/`.

## What I found

**Evaluation** (`scratch/EdgeCases.lean`, `EdgeCases.out`): 26 problems covering
no domain entry, zero-coefficient keys, empty domains (mentioned and
unmentioned), coincident bounds, negative lower bounds, upper bound only,
objective-only variables, several objectives. Every answer is right and every
reported point passes a feasibility check.

**Fuzz** (`scratch/Fuzz.lean`, `Fuzz.out`): 30000 random small problems, 26937
of them with at least one transform. Three checks, no failure in any:

| Check | Meaning | Control (failures in 3000 when broken on purpose) |
|---|---|---|
| `point` | each optimal answer is feasible for the caller's problem, keys mentioned | 517 |
| `interface` | each phase-two map satisfies the transformed constraints and is `≥ 0` on every variable the transformed problem mentions | 407 |
| `differential` | a hand encoding with no transform gives the same answer | 829 |

This is a test of the phases as much as of the transforms; it is not a proof.

**How the cases behave**: the table in `plan.md`, "How the edge cases behave".
None needs a special case in a proof.

## Decisions, and why

1. **The interface to the phases is `FeasibleNonneg tObjs tCs`**: constraints
   hold, and `0 ≤ y` on the variables the transformed objectives and
   constraints mention. Not "non-negative everywhere": the phase-two result map
   holds the objective variable, whose value can be negative, so that form is
   false for `assignmentOf m`. `IsOptimalNonneg` and `IsUnboundedNonneg` mirror
   the spec. All three equal the spec's notions when every mentioned domain is
   `nonNegative` (proved).
2. **Encode is an existence statement**, "every feasible `x` is, on the
   mentioned variables, `decode ts y` for a feasible `y`". The objective
   relation then needs to be proved once, for `decode`.
3. **The objective constant is `obj.value (decode ts (fun _ => 0))`.** No new
   definition, and the list induction needs no fact about coefficients of
   intermediate expressions.
4. **Two inductions.** Along the transform list under `FreshFor` for
   constraints and objectives; along `preprocess`'s variable list under
   `GenInv` for domains, encode and the map level. A variable's domain is a
   fact about its whole block, so the second cannot be per transform.
5. **Ids by a bound.** Freshness and distinctness are carried as "every
   mentioned id is below `nf`". No list of fresh ids, no pairwise condition.
6. **`Block`** records the seven shapes of `getTransform` without the code's
   side conditions `l ≠ u`, `l ≠ 0`; no proof uses them.
7. **Three new files**, with `Proofs/Nonneg.lean` holding only the interface so
   the phase branches can start from it.
8. **`postprocess_optimal` hides `decode`** and holds for any map `m`, junk
   keys included. The assembly needs no argument about the objective
   variable's key or about the reserved set.

## Open questions for the orchestrator

1. **Is `FeasibleNonneg` the form the phase plans will prove?** `PhaseSpec` in
   Part 6 is my guess at their statements; it is the only unverified link.
   The fuzz's `interface` check supports it.
2. **Brief point 4 (which ids the transformed problem mentions).** I state two
   one-directional facts (`mentions_of_mentions_preprocess`,
   `lowerBound_of_mentions_preprocess`), not an exact characterisation. As far
   as I can see the phases need neither: `twoPhaseSimplex` computes the
   reserved set and the maximum from `tObjs` and `tCs` themselves. Say if an
   exact "iff" is wanted; it needs `target`/`freshVars` definitions and about
   100 more lines.
3. **Counterexample theorems** for the hypotheses are not planned (the pivot
   plan had them). `EdgeCases.lean` shows the failures by `#eval` only.
4. **Item 9 of the plan** (no transform when every domain is `nonNegative`) is
   optional and unproved.
5. **Part 6** (`twoPhaseSimplex_eq_ok`, `optimizeOne_eq_ok`,
   `sound_of_phaseSpec`) is assembly work, proved in scratch. It could be
   lifted into the assembly branch as it is. One trap met there: leaving the
   reserved set as a metavariable against the unfolded `twoPhaseSimplex` timed
   out in `whnf`; `generalize hpre : preprocess … = p at h` avoids it.
6. Three files or two (`Nonneg.lean` folded into `Transforms.lean`)?

## Size of the implementation

- Scratch Parts 0 to 5: about 1330 lines, all proofs present.
- Library quality (module docs, a doc comment per theorem, `simp only`):
  I estimate 1700 to 2100 lines in the three new files, plus about 120 in
  `LinearExpr.lean` and `MapLemmas.lean`.
- The work is conversion, not discovery. The costly part is the ten `Block`
  lemmas (seven cases each, now closed by bare `simp` and `grind`) and the
  `mentions_*` lemmas; `GenInv.step` is already written out tactic by tactic.
- Risk is low. Tool notes that cost me time are in the plan's "Rules"
  (`omega` does not see through `Var`; `transformObjectives_cons` must not be
  `simp`; the `GenInv` field name).

## Not done

- The fuzz was not extended beyond three variables and three constraints.
- I did not re-read the finished `plan.md` end to end after the mechanical
  statement check; the prose was not proof-read a second time.

---

# Addendum, after the hand-over

Written once `plan-review-brief.md` existed. **`plan.md` and the scratch files
it cites are unchanged**, because they are under review. Everything here is
additive: three new scratch files and this section.

## The proof-read listed under "Not done" is done

I read the prose of `plan.md` against the scratch file and the outputs. No
statement or claim needs correcting. Two wordings to tidy in a revision:

- Line 3, "Fourth proof branch": I did not check the ordinal; drop it.
- "Every definition and theorem below is proved" (line 32) does not cover the
  optional item 9, which the same section says two paragraphs later.

Counts re-checked: 26 edge-case problems, 12 `#print axioms` lines, 10 block
lemmas, 9 fields of `GenInv`, Part 6 starting at line 1335.

## The file split was checked by compiling it

`scratch/split_check.py` reorders the scratch declarations into the planned
file order and writes two files. Both compile with no error or warning:

| File | What it shows |
|---|---|
| `SplitOrder.lean` | library additions, then `Nonneg.lean`, `Transforms.lean`, `Preprocess.lean`: no declaration uses a later file |
| `NonnegOnly.lean` | the library additions and `Nonneg.lean` (19 declarations) with `Proofs/LinearExpr` as the only import, as the plan's "Files" table claims |

## The objective variable's key is really in the map

`scratch/ObjectiveVar.lean` prints raw phase-two maps. For "minimise `x`,
`x ≥ -3`, `x` unbounded" the objective variable is 5 and the map is
`[(3, 3), (5, -3)]`. So `assignmentOf m` is negative at an id, and
"non-negative everywhere" is false of the reported point. This is the fact
behind decision 1.

## Open question 1: how the interface meets `Dict.FeasiblePoint`

The review brief names the dictionary-level predicate of branch
`proof/simplex-pivot`, which I had not seen:

```lean
def Dict.FeasiblePoint (z : Var) (dict : Dict) (x : Assignment) : Prop :=
  Dict.Sat dict x ∧ ∀ var, var ≠ z → 0 ≤ x var
```

It is non-negative everywhere except at `z`; `FeasibleNonneg` is non-negative
on the mentioned variables. Two lemmas connect them, both proved in
`scratch/Bridge.lean` (standard axioms) and both belonging in
`Proofs/Nonneg.lean`:

```lean
theorem feasibleNonneg_of_nonneg_of_ne {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} {z : Var} (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var)
    (hz : ¬ Mentions objs cs z) : FeasibleNonneg objs cs y

theorem FeasibleNonneg.exists_nonneg {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (h : FeasibleNonneg objs cs y) :
    ∃ y' : Assignment, (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var
```

How each use goes:

| Use | Step |
|---|---|
| The reported point is feasible | a `FeasiblePoint` that satisfies `tCs` is `FeasibleNonneg` by the first lemma, given that the problem does not mention `z`. `FeasibleNonneg.congr` (plan item 2) then moves to `assignmentOf m`, which differs only at slack and artificial ids |
| No competitor is better | a `FeasibleNonneg` competitor becomes non-negative everywhere by the second lemma; the objective value is unchanged (`value_congr_of_mentions`). Extending it by slack values to a `FeasiblePoint` is the phases' work |
| Infeasible | `exists_feasibleNonneg_iff` in the same file: a `FeasibleNonneg` point exists exactly when an everywhere-non-negative point satisfying the constraints does |

So the interface is deliverable from `Dict.FeasiblePoint`, and the plan's
decision 1 stands. **I recommend adding the two lemmas (and
`exists_feasibleNonneg_iff`) to item 2 of the plan** in the revision. The
second lemma uses a classical `if` on `Mentions`, as
`SpecSanity.feasiblePlain_of_feasible` does.

One thing the first row needs from the phases and not from this branch: that
`z` is not mentioned by `tObjs` or `tCs`. The solver ensures it by allocating
`z` above the reserved set, which holds every key of `tObjs`.

## New files

| File | Contents | Result |
|---|---|---|
| `scratch/Bridge.lean` | the two bridging lemmas and `exists_feasibleNonneg_iff`; `FeasibleNonneg` copied from the plan | no errors, no warnings; 3 `#print axioms` lines, all standard |
| `scratch/ObjectiveVar.lean` | raw phase-two maps of two problems | prints `(5, [[(3, 3), (5, -3)]])` and `(4, [[(1, 2), (4, -2)]])` |
| `scratch/split_check.py` | generator for the split check; usage in its header | both generated files compile |

Still not done: the fuzz stops at three variables and three constraints.
