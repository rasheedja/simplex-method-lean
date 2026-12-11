# Planner report: `proof/sound`

The plan is `docs/process/proof-sound/plan.md`. Every statement in it is
proved in `scratch/All.lean`, including

```lean
theorem solve_sound (fuel : Nat) : Sound (solve fuel)
```

with no hypothesis, no `sorry` and the standard axioms only. The proof stands
on phase one as its planner proved it in scratch, because the phase-one
library is not finished; what it takes from phase one is four theorems, listed
below.

**I found no input on which the port's answer is wrong.** With phase one's
scratch proofs, the transforms library and this scratch, all six fields of
`Sound` are checked by the kernel for every input.

## What is in the folder

| File | Contents |
|---|---|
| `plan.md` | the plan: every theorem with its Lean statement, the route, staging, rules. 835 lines |
| `scratch/All.lean`, `All.out` | the whole development, 2895 lines, of which 802 are this branch. Compiles in under three seconds; eight `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]` |
| `scratch/Prelude.lean.in`, `make_prelude.py` | phase one as its planner proved it, taken from the phase-one worktree at commit 576da6f by script. Not my work |
| `scratch/PhaseOneLib.lean.in` | the four phase-one theorems this branch uses, under their library names, proved from the prelude |
| `scratch/PhaseTwo.lean.in`, `Sound.lean.in`, `Termination.lean.in` | this branch: 469, 249 and 84 lines |
| `scratch/PhaseTwoOnPhaseOne.lean`, `make_on_phase_one.py` | the phase-two part against the real phase-one library |
| `scratch/Examples.lean`, `Examples.out` | the solver evaluated on the cases the brief names |
| `scratch/reliance.py`, `reliance.out` | which phase-one names each part uses |
| `scratch/plan.template.md`, `plan_gen.py`, `assemble.py` | the plan is generated from the scratch |

To check, from the worktree root:

    python3 docs/process/proof-sound/scratch/make_prelude.py
    python3 docs/process/proof-sound/scratch/assemble.py
    nix develop -c lake env lean docs/process/proof-sound/scratch/All.lean

`nix develop -c lake build` passes on this base (42 jobs).

## What I found

1. **No definition is needed.** The branch adds no `def`, `structure` or
   `abbrev`. `PhaseShape` and `PhaseSpec` are gone: the assembly cites the
   phase theorems, through four short lemmas that each apply one bridge lemma
   of `Nonneg.lean`. A reader of `solve_sound` reads `Spec.lean` and nothing
   else.

2. **Phase two can start now.** `Proofs/PhaseTwo.lean` uses only what
   phase-one commit 576da6f already has: `Represents`, `NonnegSolution` and
   five library lemmas. I compiled the phase-two scratch against the real
   phase-one library in its worktree (at bab42c3): no error. Only the assembly
   and the termination file wait for `Proofs/PhaseOne.lean`.

3. **From the finished phase one, four theorems and no more:**
   `findFeasibleSolutionReserving_none`, `_some`, `_error` and
   `exists_dict_findFeasibleSolutionReserving_ok`, in the forms of the
   phase-one plan's Revision 2. No helper definition of phase one is
   mentioned anywhere in this branch.

4. **The solver never reports an "impossible" error, with no assumption.**
   `twoPhaseSimplex_error : twoPhaseSimplex fuel dm objs cs = .error err → err = .outOfFuel`
   costs about 40 lines once the phases' error theorems are there. It covers
   all nine `.impossible` sites on every run. `only_error_is_outOfFuel` of
   `Proofs/Fuel.lean` says the same under the hypothesis `Terminates solve`.

5. **Termination is reduced to one statement about `simplexPivot`.**

   ```lean
   theorem terminates_of_simplexPivot
       (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
         ∃ fuel r, simplexPivot fuel z d = .ok r) :
       Terminates solve
   ```

   proved, 35 lines, and with it `solve_correct_of_simplexPivot : Correct solve`
   under the same hypothesis. So after this branch the rest of the project is
   that one hypothesis, which is what Bland's rule should give.

6. **Phase two has no failure of its own.** `optimizeFeasibleSystem` is one
   run of `simplexPivot` and a `pure`; `displayResults` and `postprocess`
   cannot fail. Its error is the error of that run, and it answers whenever
   that run answers.

7. **The three objective-row facts are two lemmas.** The value of the row is
   the existing `foldr_eq_add_evalLinear` with `d.extend x` as the assignment,
   with no hypothesis at all. The two coefficient facts are one statement
   (`coeff_phase2ObjectiveRow_eq_zero`: the row does not read `b` when no row
   of the dictionary does and `b` is basic or is not a key of the objective),
   proved with one new general lemma, `foldr_induction`. My review scratch
   had a helper definition here; it is not needed.

8. **Reserving the fixed variables is not used by any proof.** The one fact
   about the reserved set that soundness needs is that it holds every key of
   every transformed objective. This is a finding about the proof, not a
   defect: reserving more ids is harmless.

9. **The `whnf` timeout does not occur** when the reserved set is written out
   as a term instead of left for Lean to infer. The lemma that unfolds
   `twoPhaseSimplex` is about 55 lines and elaborates at once.

10. **Maximise and minimise** enter through `evalLinear_signedObjective`
    only; `restoreSign` changes one value of the reported map, at the
    objective variable, which no statement reads. `Examples.out` shows the
    key: the raw answer of phase two for `min x1 + 2 x2` holds `(6, 1)`,
    the objective value under the objective variable's id.

11. **Zero objectives and several objectives** need no special case
    (`Examples.out`, cases 1 to 3).

## Decisions, and why

1. **Phase two states its results with `NonnegSolution`**, as phase one does,
   and does not import `Nonneg.lean`. The step to `IsOptimalNonneg objs`
   needs the whole list of objectives, which phase two never sees; it belongs
   to the assembly.

2. **One lemma unfolds `twoPhaseSimplex`**, and it is an `∃` over the reserved
   set with two `↔`: when a run answers, and when it fails. Soundness uses the
   first, `twoPhaseSimplex_error` the second, termination the first backwards.
   The reserved set is quantified before the fuel because termination chooses
   the fuel last.

3. **The fields of `Sound` are five named theorems about `twoPhaseSimplex`**
   (`twoPhaseSimplex_infeasible`, `_feasible`, `_objectives`, `_optimal`,
   `_unbounded`), and `solve_sound` is six lines. A later reader who wants one
   field for the fueled function, not for `solve`, has it.

4. **`Proofs/Termination.lean` is in this branch.** The brief asks for it if
   cheap; it is 84 scratch lines. Its two conditional theorems state the
   termination interface as checked Lean, not as prose.

5. **The plan is generated**, like the phase-one plan, with the fault of that
   generator fixed: a statement ends at the first `:=` outside every bracket,
   and the script checks that every theorem of the three new parts is in the
   plan. Each copied statement carries its doc comment and its line number in
   `All.lean`.

## Open questions for the orchestrator

1. **Is the hypothesis of `terminates_of_simplexPivot` the statement the
   termination branch will prove?** It asks for `d.Feasible z` and `z ∈ d`
   and nothing else. If Bland's argument turns out to need more about the
   dictionary, the two theorems that hand over a dictionary
   (`exists_dict_findFeasibleSolutionReserving_ok`, which phase one is about
   to commit, and `exists_dict_optimizeFeasibleSystem_ok`) have to export
   that too. I believe `Feasible` is enough, but nobody has written the proof.
2. **When to start.** Commits 1 and 2 need a base with phase-one commit
   576da6f and the transforms branch. That base can be made today. Waiting
   for phase one to finish costs nothing but time.
3. **`only_error_is_outOfFuel` in `Fuel.lean`** becomes a special case of
   `twoPhaseSimplex_error`. The plan leaves `Fuel.lean` alone and says so in
   the new module doc. Say if you want it removed or restated.
4. **`foldr_induction` goes into `LinearExpr.lean`.** It is the one edit to an
   existing proof file. Phase one does not touch that file. If you want this
   branch to edit no shared proof file at all, it can live in `PhaseTwo.lean`.
5. **Five lemmas are named `FeasibleSystem.Represents.*`** in files other
   than the one that defines `Represents`, for dot notation
   (`h.feasible_insert_phase2ObjectiveRow hkeys`). Say if you prefer plain
   names.
6. **A total solver.** `sound_totalByDoubling` in `SpecTerminationSanity.lean`
   turns `Correct solve` into `Sound` of a total solver. It needs
   `Terminates solve` without a hypothesis, so it is not in this branch.

## Size, honestly

| Part | Scratch lines | My estimate in library style |
|---|---|---|
| `LinearExpr.lean`, one lemma | 20 | 25 |
| `PhaseTwo.lean` | 450 | 600 to 680 |
| `Sound.lean` | 249 | 300 to 350 |
| `Termination.lean` | 84 | 120 to 150 |
| Total | about 800 | 1050 to 1200 |

The factor is lower than on the phase-one branch because this scratch is
closer to library style already: every theorem has its doc comment and its
final statement, and the assembly and termination parts have no bare `simp`.
The work left is three module docs, 11 bare `simp` or `simp_all` calls in the
phase-two part, and a few `grind` calls on goals that are not arithmetic. The
two longest proofs are `optimizeFeasibleSystem_optimal` (35 lines) and
`terminates_of_simplexPivot` (35 lines). Four commits, none over about 350
lines; one implementor is enough.

## Not done

- The scratch is not compiled against the finished phase-one library, which
  does not exist yet. The phase-two part is compiled against what exists.
- No statements-check file and no `axioms.out` in the manner of the
  transforms branch's `impl-check/`; the plan asks the implementor for both.
- No fuzzing: with `solve_sound` proved I did not see what it would add.
- Bland's rule.

No tracked file was edited and no git writes were made. I ran
`lake env lean` twice in the phase-one worktree on a file that lives in this
worktree; nothing was written there.
