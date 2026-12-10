# Planner report: `proof/phase-one`

The plan is `docs/process/proof-phase-one/plan.md`. Every statement in it is
proved in `scratch/All.lean`: the three main theorems about
`findFeasibleSolutionReserving` ("infeasible" is true, "feasible" comes with a
postcondition, the only error is out of fuel) follow from the three
simplify-system statements the brief allows me to assume, with no `sorry` and
the standard axioms only.

**I found no input on which the port's answer is wrong.** Phase one is sound
as written.

## What is in the folder

| File | Contents |
|---|---|
| `plan.md` | the plan: definitions, every theorem with its Lean statement, the route, rules |
| `scratch/All.lean` | the whole development, about 2100 lines, scratch style. Compiles in about two seconds, no errors, no warnings |
| `scratch/Part0.lean`, `Part1.lean.in` … `Part6.lean.in`, `assemble.py` | the sources of `All.lean`. Scratch files cannot import one another, so `assemble.py` joins them |
| `scratch/plan.template.md`, `plan_gen.py`, `plan_extract.py` | the plan is generated: each Lean statement in it is copied by script from `All.lean`, so the plan and the scratch cannot drift apart |

To check:

    python3 docs/process/proof-phase-one/scratch/assemble.py
    nix develop -c lake env lean docs/process/proof-phase-one/scratch/All.lean

Expected: five `#print axioms` lines, all
`[propext, Classical.choice, Quot.sound]`, and nothing else.

## What I found

1. **`runPhaseOne` splits cleanly in two.** Everything before
   `if artificialVars.isEmpty` builds a `FeasibleSystem` and uses no fuel; the
   rest takes that value. I wrote the two halves as functions
   (`phaseOneStart`, `phaseOneFinish`) and proved
   `runPhaseOne = phaseOneStart >>= phaseOneFinish` by unfolding and `rfl`.
   The two halves are then proved separately against one interface.

2. **The first half needs one fact about distinct ids, not several.** "No row
   mentions another row's basic variable" (`RowCompat`, pairwise over the
   built rows) gives three things at once: the keys handed to
   `TreeMap.ofList` are distinct, so no row is silently dropped; the start
   dictionary is `WellFormed`; and the lookup of a row can be characterised.
   It is proved by induction through `mapAccumLM` from the matching fact about
   slack variables through `mapAccumL`. No argument by position in the list is
   needed anywhere.

3. **The objective identity needs the artificial variables to be basic.** At
   every solution of the start dictionary, the objective variable equals minus
   the sum of the artificial variables. The solver strips artificial keys
   from the artificial rows before adding them up; that changes nothing
   because a well-formed dictionary has no basic variable in any row, and
   every artificial variable is basic at the start. No permutation argument
   is needed: the verdict only asks whether a sum of non-negative terms is 0.

4. **The "could not pivot" branch cannot happen.** The phase-one objective is
   at most 0 on feasible points, so `simplexPivot` cannot answer "unbounded".
   The solver's `none` in that branch is unreachable, and the proof of
   "infeasible" closes it by contradiction.

5. **Erasing a redundant row loses no solution and gains none**, among points
   with the artificial variables at 0. `removeBasic` erases the row of an
   artificial variable only when its constant is 0 and every non-artificial
   coefficient is 0; at such a point the erased equation reads `0 = 0`.

6. **The returned dictionary has an objective row exactly when there are
   artificial variables** (`findFeasibleSolutionReserving_objective_mem_iff`).
   With them it is the stale phase-one objective row; phase two overwrites
   it. So the postcondition speaks of `fs.dict.erase fs.objectiveVar`.

7. **All nine `.impossible` sites are excluded on phase one's paths.** The
   error theorem was cheap once the invariants for soundness were there: the
   invariant of the `removeBasic` fold carries "every artificial basic row
   has constant 0", and `toTableauRow` is shown not to throw on the equations
   `systemInStandardForm` produces.

8. **The lemma deferred from the fuel review does not fit.**
   `foldlM_eq_ok_forall_mem` has no invariant, and the fold of `removeBasic`
   needs its invariant to reach the per-element goal. The plan adds
   `foldlM_eq_ok_of_forall_mem` instead (invariant and per-element goal in one
   introduction lemma). The deferred lemma is proved in scratch for the
   record.

## Decisions, and why

1. **The problem predicate is `NonnegSolution cs y`**: non-negative at every
   variable, and every constraint holds. It is what the brief sketches, and
   it is the strongest form for "feasible" (the witness really is
   non-negative everywhere) and sufficient for "infeasible".

2. **The postcondition is one structure, `FeasibleSystem.Represents`**, with
   seven fields. `extend` and `restrict` are the correspondence; `fresh` is
   freshness in the one form a consumer uses ("an id of `cs` or `reserved` is
   not a slack variable, an artificial variable or the objective variable").
   I did not expose numeric bounds on ids: nothing outside Part A needs them.

3. **`restrict` concludes "the constraints hold", not `NonnegSolution`.** A
   feasible point of a dictionary can be negative at the objective variable.

4. **Two proof-side definitions that compute** (`phaseOneStart`,
   `phaseOneFinish`). The alternative is one inversion lemma about
   `runPhaseOne` with a twenty-line existential; the definitions make the
   interface between the two halves a plain hypothesis.

5. **Consumer check.** Part 6 of the scratch file derives, from `Represents`
   and three facts about a phase-two objective row taken as hypotheses, that
   the phase-two start dictionary is `Feasible`, and that "optimal" and
   "unbounded" transport to `cs`. So the postcondition is enough for the use
   the brief names. The three hypotheses (the row has coefficient 0 at every
   basic variable and at the objective variable, and its value is the
   objective's) are phase two's to prove; I did not check them against
   `phase2ObjectiveRow`.

## How this meets the transforms plan

The transforms plan appeared while I was working
(`lean-transforms/docs/process/proof-transforms/plan.md`). It states its
results with `FeasibleNonneg objs cs y`, which asks for non-negativity only
at the mentioned variables, and its planner's report already names the bridge
to an everywhere-non-negative point: `feasibleNonneg_of_nonneg`,
`FeasibleNonneg.exists_nonneg` and `exists_feasibleNonneg_iff`, all assigned
to its `Proofs/Nonneg.lean`.

- "Infeasible": `∀ y, ¬ NonnegSolution cs y` gives
  `∀ y, ¬ FeasibleNonneg objs cs y` by `FeasibleNonneg.exists_nonneg`, whose
  first two conjuncts are `NonnegSolution cs y'` unfolded.
- "Feasible": `fs.Represents reserved cs` gives `∃ y, NonnegSolution cs y`
  (`Represents.exists_nonnegSolution`), and then
  `feasibleNonneg_of_nonneg`.
- Its `PhaseSpec.some` and `.feasible` are `findFeasibleSolutionReserving_some`
  and `exists_nonnegSolution`, with `Good := fun r cs fs => fs.Represents r cs`.
  Its `optimal` and `unbounded` are phase two's.

So the two plans meet without either changing, and this branch does not import
`Nonneg.lean`.

One overlap: both plans add a "constraint holds at assignments that agree on
its keys" lemma to `LinearExpr.lean`. I adopted the transforms plan's name and
statement (`holds_congr`); whichever branch lands second drops its copy.

## Open questions for the orchestrator

1. **One branch or two?** Parts A and B are independent given Part 0 and the
   definitions file. I would run them as two implementors (or two branches)
   after a first small commit of Part 0 and `PhaseOneDefs.lean`; Part C is
   then about a hundred lines. One implementor in the order 0, Defs, B, A, C
   also works.
2. **`proof/simplify-system` must be underneath** before
   `phaseOneStart_ok`, `phaseOneStart_spec` and
   `findFeasibleSolutionReserving_none` can be stated without a hypothesis.
   Everything else can be written now. When it is linearised, check its three
   theorems against the forms under "What is assumed" in the plan; I took them
   from its Revision 2, not from an implementation.
3. **Where `NonnegSolution` lives.** I put it in `PhaseOneDefs.lean`. If you
   prefer one home for the non-negative problem, it could move to the
   transforms branch's `Nonneg.lean` at linearisation; it is two lines.
4. **Are computing definitions in a proof file acceptable?** See decision 4.
5. **`foldlM_eq_ok_forall_mem`**: the plan does not add it. Say if you want it
   in `ExceptLemmas.lean` anyway; the proof is in scratch.
6. **Two fields of `Represents` have no consumer yet**: `artificial_not_mem`
   and `artificial_not_key`. The brief asks for them and they are cheap, so
   they are in. The phase-two consumer check does not use them.

## Size, honestly

| Part | Scratch lines | My estimate in library style |
|---|---|---|
| 0, library additions | 220 | 300 |
| Defs | 155 | 250 |
| A, first half | 890 | 1150 to 1350 |
| B, second half | 610 | 800 to 950 |
| C, whole | 110 | 200 |
| Total | about 1985 | 2700 to 3050 |

(`All.lean` has another 95 lines, the phase-two consumer check, which is not a
deliverable.) This is more than the pivot and `simplexPivot` branches together
(about 2000 lines of library). The statements are settled, so the work is turning scratch
proofs into library proofs. The long ones:

- `phaseOneStart_spec`: 160 lines in scratch, nine fields, each short once the
  pieces are named;
- `IsPhaseOneStart.represents_of_removeInv`: 85 lines, of which the field
  `restrict` is 60;
- `removeBasic_step` and `tableauRows_pairwise`: 60 lines each.

About 25 lines of the scratch use bare `simp`, and some of its 23 `grind` calls
are on goals that are not arithmetic; those need rewriting by hand, as in the
earlier branches.

## Not done

- The four corollaries for `findFeasibleSolution` (each is its `Reserving`
  theorem at `∅`).
- `holds_congr` in the transforms plan's explicit-argument form; the scratch
  has the same lemma with implicit arguments.
- No fuzzing or `#eval` checks: with the statements proved I did not see what
  they would add. The earlier instrumented run
  (`docs/process/proof-simplex-pivot/scratch/StartDicts.lean`) remains the
  test-level evidence for the start dictionaries.

No tracked file was edited and no git writes were made.
