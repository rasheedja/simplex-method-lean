# Plan review, round 1: `proof/phase-one`

**Verdict: changes needed.**

No statement of the plan is wrong, and `FeasibleSystem.Represents` does not
have to change: I proved phase two's "optimal" and "unbounded" from it on the
real `optimizeFeasibleSystem`, and with them all six fields of the assembly's
`PhaseShape`. One change is a must: the error theorem is not in the form
termination needs (point 3c). The rest are a truncated statement in the plan,
the staging, and who owns the shared files.

| # | Kind | Point |
|---|---|---|
| 1 | none | The three simplify-system theorems are the assumed forms exactly; the hypothesis is discharged |
| 2 | minor | The definitions say what their comments say; computing definitions are sound here. One field name misleads; two fields have no consumer |
| 3a | none | Assembly: `PhaseShape` is met, all six fields proved |
| 3b | none | Phase two: `Represents` is enough. The three objective-row facts are true of `phase2ObjectiveRow`, proved |
| 3c | must | "The only error is out of fuel" gives termination nothing on its own; add the link to the one `simplexPivot` call |
| 4 | should | Stage as seven commits, none over about 500 lines; split Part A into two files |
| 5 | should | This branch should not edit `LinearExpr.lean`, and should add one lemma, not three, to `MapLemmas.lean` |
| 6 | should | Plan text: one statement is cut off, the base and "What is assumed" are out of date |
| 7 | minor | `foldlM_eq_ok_of_forall_mem` should use the section's universes |

## Evidence

All in `docs/process/proof-phase-one/review-scratch/`. Run from the worktree
root.

| File | Contents | Result |
|---|---|---|
| `Review.lean.in`, `assemble.py`, `ReviewAll.lean`, `ReviewAll.out` | `ReviewAll.lean` is the planner's `scratch/All.lean` unchanged, followed by my sections R1 to R5 (450 lines). `python3 docs/process/proof-phase-one/review-scratch/assemble.py`, then `nix develop -c lake env lean docs/process/proof-phase-one/review-scratch/ReviewAll.lean` | exit 0, no error, no warning; 12 `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]` |
| `FoldUniverses.lean` | point 7 | exit 0; axioms `[propext]` |

Also checked:

- `nix develop -c lake build` on this base (97e9b3a): passes, 36 jobs.
- The planner's `All.lean` compiles on this base with the five axiom lines
  its report gives. I did not run the planner's `assemble.py`, because it
  writes outside `review-scratch/`; I assembled the parts into a copy and
  compared: byte-identical to `All.lean`.
- Plan against scratch, by script: 101 declarations in the plan's Lean blocks.
  88 are in `All.lean` word for word. The other 13 are the expected ones: the
  three assumed theorems, `holds_congr`, and nine whose scratch form takes
  `(S : SimplifyFacts)` or `(A : StartFacts)`. The script does not catch a
  statement that is cut short; I found one by reading (point 6).

Not checked: the proofs' style; the size estimate beyond one comparison
(point 4); whether this branch's names clash with files the transforms branch
has not written yet (`Nonneg.lean`, `Transforms.lean`, `Preprocess.lean`).
Bland's termination is a hypothesis in R5; nobody has proved it.

Nothing tracked was edited and no git write was made.

## 1. Assumptions now real (none)

`Proofs/SimplifySystem.lean:679`, `:714`, `:748` are the three statements
under "What is assumed" (`plan.md:57-71`), binder for binder. In R1 each
assumed statement is written out as the plan prints it and closed by the
library theorem with `@` and nothing else, and

```lean
theorem simplifyFacts : SimplifyFacts :=
  ⟨@not_holds_of_contradictingConstantConstraints_ne_nil, @variableConstraints_holds_iff,
    @mem_lhs_of_mem_variableConstraints⟩
```

gives `real_none`, `real_some`, `real_error`: the three main theorems with no
hypothesis.

**Change:** see point 6 (the plan still describes them as assumptions).

## 2. The definitions (minor)

**`NonnegSolution`.** Says what its comment says. Its negation is the
assembly's `PhaseShape.none` after currying (`phaseShape`, field `none`, is
`fun .. h y hy0 hyc => real_none h y ⟨hy0, hyc⟩`).

**`Represents`, field by field.** "Used" means used in R3 and R4, where phase
two and the assembly's shape are proved from it.

| Field | Says what the comment says | Used by phase two / assembly | Remark |
|---|---|---|---|
| `feasible` | yes | yes: start of `simplexPivot`, and `WellFormed` gives row fact 1 | |
| `objective_not_key` | yes ("no row reads the objective variable") | yes: `insert_objective`, row fact 2 | the name says "not a key", the statement says coefficient 0; see below |
| `fresh` | yes | yes: every transport step, and `PhaseShape.fresh` | mutual distinctness of slack, artificial and objective ids is not stated and is not needed: R3 and R4 go through without it |
| `artificial_not_mem` | yes | no | no consumer; cheap; keep |
| `artificial_not_key` | yes | no | no consumer; cheap; keep |
| `extend` | yes | yes: "no worse than every solution" | |
| `restrict` | yes | yes: "the reported point satisfies `cs`", "unbounded" | |

None is vacuous: `exists_nonnegSolution` builds a feasible point of
`fs.dict.erase fs.objectiveVar`, so `restrict` has something to apply to, and
`extend` is applied to an arbitrary solution in R3. None is over-strong in a
way that hurts: all seven are proved. None is unusable: the five that phase
two needs were used as stated, with no extra lemma about `Represents`.

**`objective_not_key`** (both structures). `artificial_not_key` concludes
`a ∉ row.varMapSum`; `objective_not_key` concludes
`coeff row.varMapSum fs.objectiveVar = 0`, which is weaker and is the right
statement (after pivots only `WellFormed` is known, and that is about
coefficients). A phase-two implementor who reads the two names side by side
will expect the same form.

**Change:** rename the field `objective_not_key` to `coeff_objective_eq_zero`
in `FeasibleSystem.Represents` and in `IsPhaseOneStart`. No statement changes.

**`phaseOneStart`, `phaseOneFinish`, `runPhaseOne_eq`.** Sound as a device.
`runPhaseOne_eq` is proved by unfolding and `rfl`, so the kernel has checked
that the two halves are the solver's text; if the solver changes, that theorem
stops compiling, which is the alarm one wants. The two functions are never
run and appear in no main theorem: `findFeasibleSolutionReserving_none`,
`_some`, `_error` mention only the solver, `NonnegSolution` and `Represents`.
So they add nothing a reader of the result has to trust.

**Change:** follow the convention of `Proofs/SimplifySystem.lean` (commit
97e9b3a): the module doc of `PhaseOneDefs.lean` says that `phaseOneStart`,
`phaseOneFinish`, `IsPhaseOneStart` and the helper definitions are for the
proofs of the phase-one files only, that no main theorem mentions them and a
later file should not either; each doc comment ends "For the proofs of the
phase-one files only." Point 3c keeps that promise true for the termination
branch.

## 3. The three main theorems against their consumers

### 3a. The assembly (none)

R4 copies `PhaseShape` from
`lean-transforms/docs/process/proof-transforms/review-scratch/Bridge.lean`
and proves

```lean
theorem phaseShape : PhaseShape (fun r cs fs => fs.Represents r cs)
```

`none`, `some`, `fresh`, `feasible` are one line each from the plan's main
theorems and `exists_nonnegSolution`. `optimal` and `unbounded` are 3b. So the
assembly's whole demand on the two phases is met with `Represents` as it
stands.

### 3b. Phase two (none)

**The three facts are true of the real row** (R2), with these hypotheses:

| Fact of Part 6 | Theorem in R2 | Needs |
|---|---|---|
| `hbasic`: coefficient 0 at every basic variable | `phase2Row_coeff_basic` | `d.WellFormed` only |
| `hself`: coefficient 0 at the objective variable | `phase2Row_coeff_objective` | no row reads `z` (`objective_not_key`), and `z ∉ obj.objective` |
| `hvalue`: at a solution of `d.erase z` the row has the signed objective's value | `phase2Row_value` | `z ∉ obj.objective` only |

`z ∉ obj.objective` follows from `fresh` when the objective's keys are
reserved, which is `PhaseShape`'s hypothesis and what `twoPhaseSimplex` does.
Behind them are two identities with no hypothesis at all, both from
`foldr_eq_add_evalLinear`, which the library already has for this fold:

```lean
theorem value_phase2ObjectiveRow (obj : ObjectiveFunction) (d : Dict) (x : Assignment) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) (d.extend x)
```

and the same for a coefficient. One thing the planner's Part 6 does not say:
`phase2ObjectiveRow` is given `fs.dict`, which with artificial variables
still holds the stale phase-one objective row under `fs.objectiveVar`. That
row is never substituted, because the objective does not mention
`fs.objectiveVar`. So the stale row needs no fact of its own, and
`findFeasibleSolutionReserving_objective_mem_iff` has no consumer in phase two
(`Dict.Feasible.insert_objective` does not care whether `z` already has a
row).

**"Optimal" and "unbounded" on the real code** (R3):

```lean
theorem phaseTwo_optimal (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y : Assignment, (∀ v, 0 ≤ y v) → (∀ c ∈ cs, c.Holds y) → obj.NoWorse (assignmentOf m) y

theorem phaseTwo_unbounded (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound
```

These are about the map `displayResults` reports, not about the basic
solution: `assignmentOf_displayed` reads the reported map as 0 at a slack or
artificial variable and the basic solution elsewhere, and `fresh` says `cs`
and the objective look at neither. For "unbounded" the point `simplexPivot`
gives may be negative at the objective variable; it is set to 0 there, which
`fresh` allows. Both proofs use the planner's `consumer_*` lemmas unchanged.

**Change:** none to any definition or theorem. In "Out of scope"
(`plan.md:962-968`) add: the three hypotheses of Part 6 are proved of
`phase2ObjectiveRow`, and "optimal" and "unbounded" of
`optimizeFeasibleSystem`, in `review-scratch/Review.lean.in` (R2, R3); the
phase-two plan starts from there.

### 3c. The error theorem (must)

`Terminates` asks for one amount of fuel with which the solver answers. The
termination review (`docs/process/termination-spec/review-round1.md`, "What
the proof needs", item 3) plans it as: `simplexPivot` stops on every feasible
dictionary; phase one makes one call; lift with `simplexPivot_eq_ok_of_le`.
The step in between is "phase one answers with every fuel with which its one
call answers". The plan's

```lean
theorem findFeasibleSolutionReserving_error {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel
```

does not give that step. A fueled function that never answers satisfies the
same shape (R5, last `example`). To use it, the termination branch would have
to open `runPhaseOne` again and redo the case analysis of
`phaseOneFinish_error`, citing `phaseOneStart`, `phase1System` and
`IsPhaseOneStart`. The plain form is also the less useful half for the end
result: `only_error_is_outOfFuel` (`Proofs/Fuel.lean:481`) already derives it
for the whole solver from `Terminates`.

The planner's proof of `phaseOneFinish_error` has the missing fact in hand
(`hsp`, `All.lean:954-962`) and drops it.

**Change 1.** In B7 (`plan.md:796-798`) state

```lean
theorem phaseOneFinish_error (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel
```

It is the scratch proof with one more line in the `error e` case; the other
cases end in a contradiction already. (`phaseOneFinish_error'` in R5 proves
it on top of the old statement, which is clumsier than the direct proof.)
`runPhaseOne_error` uses `.1`.

**Change 2.** In Part C add, after `findFeasibleSolutionReserving_error`
(which stays):

```lean
/-- Phase one answers with every fuel with which its one run of `simplexPivot`
answers. The dictionary of that run is feasible, has its objective row, and is
fixed by the problem before the fuel is chosen. -/
theorem exists_dict_findFeasibleSolutionReserving_ok (reserved : TreeSet Var)
    (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o
```

Proved in R5 from `phaseOneStart_ok`, `phaseOneStart_spec`,
`feasible_phase1System` and Change 1. It mentions no helper definition, so
the termination branch does not have to (point 2). Where phase one makes no
call (a constant contradiction) any feasible dictionary will do; R5 uses a
one-row dictionary (`feasible_dummy`). `phaseOne_terminates` in R5 is the use:
from "`simplexPivot` answers with some fuel on every feasible dictionary that
has its objective row", as a hypothesis, it gives
`∃ fuel o, findFeasibleSolutionReserving fuel reserved cs = .ok o` in three
lines. The implementor may rename the theorem.

**Change 3.** In the paragraph on the nine sites (`plan.md:848-856`) add one
sentence: the form the termination branch uses is
`exists_dict_findFeasibleSolutionReserving_ok`.

## 4. Split and order (should)

**Size.** 2700 to 3050 lines is plausible; expect the top. The one comparison
I have on this base: the simplify-system scratch proof (`Prove.lean`, 497
lines) became 757 library lines, a factor of 1.5, and 1985 × 1.5 is about
3000. `PhaseOneStart.lean` at 1150 to 1350 lines would be the largest file of
the library by a third (`LinearExpr.lean` has 890).

**Parts A and B are independent**, as the plan says. I checked it by search:
the scratch of Part A (`All.lean:1089-1947`) uses none of Part 0's additions
to `Dict.lean`, `Feasible.lean` or `ExceptLemmas.lean` and not
`mem_ofList_iff`; the scratch of Part B (`:271-977`) uses neither
`pairwise_forall_mem` nor `max?_getD_bounds` nor `le_maxVar`.

**Change:** replace the table of "The shape of the work" and the paragraph
after it (`plan.md:38-50`) by seven commits. Estimates are library lines.

| # | Commit | File | Scratch | Lines | Needs, as exact statements |
|---|---|---|---|---|---|
| 1 | Part 0 | `Dict.lean`, `Feasible.lean`, `ExceptLemmas.lean`, `MapLemmas.lean` (one lemma, point 5) | `:117-212`, `:328-348`, `:368`, `:511-538` | 250 | nothing |
| 2 | Defs | `PhaseOneDefs.lean` | `:18-22`, `:47-115`, `:277-326` | 250 | `Dict.Feasible.erase` of commit 1 |
| 3 | B, first half: B1, B2, B3, B5 | `PhaseOneFinish.lean` | `:214-265`, `:350-509`, `:570-675` | 450 | commits 1 and 2; `pivot_feasible_of_constant_eq_zero`, `pivot_sat_iff_of_wellFormed`, and the `Pivot.lean` lemmas the scratch of `removeBasic_step` names |
| 4 | B, second half: B4, B6, B7 | `PhaseOneFinish.lean` | `:685-977` | 450 | commit 3's `IsPhaseOneStart.*` lemmas, `RemoveInv`, `foldlM_removeBasic`; `simplexPivot_optimal`, `_unbounded`, `_error` |
| 5 | A, one element: A1, A2, A3 | `PhaseOneRows.lean` (new) | `:1089-1350` | 400 | nothing of this branch |
| 6 | A, the lists and the start state: A4, A5 | `PhaseOneStart.lean` | `:1354-1947` | 900 | commit 2; the statements of A1 to A3; `variableConstraints_holds_iff`, `mem_lhs_of_mem_variableConstraints` |
| 7 | C, and the checks | `PhaseOne.lean` | `:1012-1083`, R5 | 250 | `runPhaseOne_eq`; `phaseOneStart_ok`, `phaseOneStart_spec`; `phaseOneFinish_some`, `_none`, `_error`, `_objective_mem_iff`; `not_holds_of_contradictingConstantConstraints_ne_nil` |

- Order for one implementor at a time: 1, 2, 3, 4, 5, 6, 7. B goes before A
  because it is the consumer of `IsPhaseOneStart`: if a field turns out
  awkward in library style, that is found before 1300 lines are written to
  establish it. With two implementors, 3 and 4 run beside 5 and 6 after 2.
- Commit 6 is still the largest. If the implementor's context is short, cut
  it between A4 and A5 (`:1647`); the interface is the statements of A4.
- Each implementor gets the plan section of its commit, the scratch range, and
  the "Needs" column as statements. Nobody needs the whole plan.
- The interfaces are already fixed by the plan: `IsPhaseOneStart` between A
  and B, the statements of A1 to A3 between commits 5 and 6.

**What can be cut or deferred** without weakening the three main theorems.
Little: the plan has almost no slack.

- `phaseOneFinish_objective_mem_iff`, `findFeasibleSolutionReserving_objective_mem_iff`
  and its `findFeasibleSolution` corollary: no consumer (3b). About 30 lines.
  Keep them if a fact about the stale row is wanted on record; otherwise cut.
- The four `findFeasibleSolution` corollaries: `twoPhaseSimplex` calls the
  `Reserving` form, so the assembly does not need them. One line each; keep.
- `Represents.artificial_not_mem`, `artificial_not_key`: no consumer, about
  12 lines; keep (point 2).
- `foldlM_eq_ok_forall_mem`: already out. Agreed.

## 5. Shared files (should)

The transforms implementor has already written its additions in its working
tree (`lean-transforms`, uncommitted, same base 97e9b3a):
`LinearExpr.lean` hunks at lines 45 and 889, `MapLemmas.lean` hunks at lines
20 and 242. Its plan touches none of `Dict.lean`, `Feasible.lean`,
`ExceptLemmas.lean`.

| Item | In this plan | In transforms | Owner | Change to this plan |
|---|---|---|---|---|
| `holds_congr` | `LinearExpr.lean`, new last section (`plan.md:307-314`) | written: `holds_congr (c x y) (h)`, section "Constraints and objectives" | transforms | do not add it. Use `SpecSanity.holds_congr c x y h`, which is on the base and is one direction of it; the scratch uses one direction at each of its four sites (`All.lean:811`, `:1443`, `:1466`, `:1916`). This branch then does not edit `LinearExpr.lean`. Delete `plan.md:307-314` |
| `le_max?_getD`, `mem_collectAllVars` against `le_maxVar` | `le_maxVar` in `PhaseOneStart.lean`, proved inline (`All.lean:1658-1674`) | `le_max?_getD` written in `MapLemmas.lean`; `mem_collectAllVars` assigned to `Nonneg.lean` | transforms owns its two; this branch keeps `le_maxVar` | none now. Add one sentence at A5: after both branches land, the proof of `le_maxVar` becomes those two lemmas; the statement stays |
| `max?_getD_bounds` | `MapLemmas.lean` (`plan.md:395-398`) | none (it is about `List.max?`; `le_max?_getD` is about `TreeSet.max?`) | this branch | one user, `phaseOneStart_spec`: put it in `PhaseOneStart.lean`, as the transforms review did with `mem_zip_map` |
| `pairwise_forall_mem` | `MapLemmas.lean` (`plan.md:387-390`) | none | this branch | one user, `phaseOneStart_spec`, and it is about core `List.Pairwise`: put it in `PhaseOneStart.lean` |
| `mem_ofList_iff` | `MapLemmas.lean` (`plan.md:392-393`) | none | this branch | keep in `MapLemmas.lean`: Part B uses it six times and phase two needs it for `displayResults` (R3). Put it in the section "`keysSet` and `unions`", directly before `mem_keysSet` (`MapLemmas.lean:204`), with no new "Contents" bullet; that is clear of both transforms hunks. State it with its own binder: `theorem mem_ofList_iff {l : List Var} {a : Var} : a ∈ (TreeSet.ofList l : TreeSet Var) ↔ a ∈ l` |
| `Linear.lean` | not mentioned | three import lines | both | add to the plan: five import lines (four files of the plan and `PhaseOneRows.lean`). Both branches append at the same place; whoever lands second keeps both sets |
| `Dict.lean`, `Feasible.lean`, `ExceptLemmas.lean` | Part 0 | untouched | this branch | add to the plan: each has a "Contents" list in its module doc; one bullet per new section or lemma group |
| `NonnegSolution` against `Nonneg.lean` | `PhaseOneDefs.lean` | `FeasibleNonneg` and the bridge | each its own | none. R4 shows the assembly needs no lemma between them beyond unfolding |

Also correct `plan.md:307-309`: the transforms section is named "Constraints
and objectives" since its Revision 2, not "Constraints, objectives and
feasibility".

## 6. Plan text (should)

1. **`phaseOneStart_eq_ok` is cut off.** `plan.md:581-597` ends at
   `slackVars` and closes the block; the statement runs on to `All.lean:1749`.
   The extraction script stops at a line that ends in `:=`, and
   `slackVars :=` is one. An implementor working from the plan alone has half
   a statement. **Change:** paste `All.lean:1722-1749`.
2. `plan.md:548-551`: `RowCompat.symm` is printed with its proof, and
   `tableauOf` a second time without its body (it is defined at
   `plan.md:262-264`). **Change:** drop the proof term and the second
   `tableauOf`.
3. **The base.** `plan.md:3-5` and `:52-77` describe `proof/simplify-system`
   as not yet underneath, and `:608-609`, `:802-805` describe `SimplifyFacts`
   and `StartFacts` as live hypotheses. **Change:** the branch is on
   `proof/simplify-system`; "What is assumed" becomes "What is used from
   `Proofs/SimplifySystem.lean`"; `PhaseOneStart.lean` and `PhaseOne.lean`
   import it; the scratch hypothesis `S` is `simplifyFacts` of
   `review-scratch/Review.lean.in`.
4. Two scratch lemmas that other proofs use are not in the plan:
   `IsPhaseOneStart.artRow_coeff_objective` (`All.lean:421`) and
   `IsPhaseOneStart.sum_nonneg` (`:451`). **Change:** list them in B3, or say
   that B3's helpers are the implementor's choice.

## 7. `foldlM_eq_ok_of_forall_mem` (minor)

The plan states it with `{ε α β : Type}` (`plan.md:371`). The `FoldlM`
section of `ExceptLemmas.lean` has `{ε : Type u} {α : Type w} {β : Type v}`,
and the file's conventions say statements are generic in the universes as far
as `Except` allows. The planner's proof goes through unchanged at those
universes (`FoldUniverses.lean`).

**Change:** drop `{ε α β : Type}` from the statement so the section's
variables apply, as in `foldlM_eq_ok_of_forall` next to it.

## Open questions of the planner's report

| # | Question | Review |
|---|---|---|
| 1 | One branch or two? | One branch, seven commits (point 4) |
| 2 | `proof/simplify-system` underneath | Done; the forms match exactly (point 1) |
| 3 | Where `NonnegSolution` lives | `PhaseOneDefs.lean`. The assembly needs nothing more (3a) |
| 4 | Computing definitions in a proof file | Acceptable, marked internal (point 2) |
| 5 | `foldlM_eq_ok_forall_mem` | Leave it out |
| 6 | The two fields without a consumer | Confirmed without a consumer in phase two; keep (point 2) |

## Changes to the plan, in one list

1. `phaseOneFinish_error` concludes the conjunction of 3c; add
   `exists_dict_findFeasibleSolutionReserving_ok` to Part C; one sentence in
   the paragraph on the nine sites (3c).
2. Seven commits and `PhaseOneRows.lean` in place of the five-part table
   (point 4).
3. No `holds_congr` in this branch; `pairwise_forall_mem` and
   `max?_getD_bounds` move to `PhaseOneStart.lean`; `mem_ofList_iff` gets its
   place and its own binder; import lines and "Contents" bullets are named
   (point 5).
4. Paste the full `phaseOneStart_eq_ok`; tidy `plan.md:548-551`; bring the
   base and "What is assumed" up to date; list the two helpers (point 6).
5. Rename `objective_not_key` to `coeff_objective_eq_zero`; mark the helper
   definitions internal (point 2).
6. `foldlM_eq_ok_of_forall_mem` with the section's universes (point 7).
7. "Out of scope" points to R2 and R3 for phase two (3b).
