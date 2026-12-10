# Plan: phase one gives true answers

Branch `proof/phase-one`, on `proof/simplex-pivot`. It also needs three
theorems of `proof/simplify-system` (named under "What is assumed"), so that
branch has to be underneath before Parts A and C can be finished.

Every statement in this plan is proved in
`docs/process/proof-phase-one/scratch/All.lean` (about 2100 lines, scratch style,
no `sorry`, standard axioms only), with the three simplify-system theorems as
hypotheses. Line numbers below are in that file.

## Intention

`findFeasibleSolutionReserving fuel reserved cs` answers `none`
("infeasible"), `some fs` ("feasible, and here is a dictionary to optimise
over"), or an error. Prove that for a constraint list `cs` over non-negative
variables:

- `none` is true: no non-negative assignment satisfies `cs`;
- `some fs` is true, and `fs` is a faithful dictionary form of `cs`, in the
  form phase two needs to carry "optimal" and "unbounded" back to `cs`;
- the only error is running out of fuel.

No algorithm, spec or test file is edited.

## The shape of the work

`runPhaseOne` has two halves that meet in one value. The first half builds a
start state: a dictionary with no objective row, the slack and artificial
variables, and the id of the objective variable. It uses no fuel and looks at
no solution. The second half inserts the phase-one objective row, runs
`simplexPivot`, reads the verdict, and removes the artificial variables. The
value that passes between them is a `FeasibleSystem`: when there are no
artificial variables the second half returns it unchanged.

The plan follows that split:

| Part | What | New file | Scratch lines |
|---|---|---|---|
| 0 | library additions: `Sat`, `WellFormed`, `Feasible` under `insert` and `erase`; one `foldlM` lemma; small list and set lemmas | existing files | 220 |
| Defs | the predicates and the two halves as functions, with `runPhaseOne = start >>= finish` | `Proofs/PhaseOneDefs.lean` | 155 |
| A | the first half establishes `IsPhaseOneStart` | `Proofs/PhaseOneStart.lean` | 890 |
| B | from `IsPhaseOneStart`, the second half is sound | `Proofs/PhaseOneFinish.lean` | 610 |
| C | the theorems about `runPhaseOne`, `findFeasibleSolutionReserving`, `findFeasibleSolution` | `Proofs/PhaseOne.lean` | 110 |

**Parts A and B do not depend on each other.** Each needs Part 0 and Defs
only. A is list manipulation and fresh ids; B is dictionaries and
`simplexPivot`. They can be two branches, or two implementors on one branch
after Part 0 and Defs are in, or one implementor in the order 0, Defs, B, A,
C. The interface between them is the structure `IsPhaseOneStart`, fixed below.

## What is assumed

From `proof/simplify-system` (`Proofs/SimplifySystem.lean`; statements as in
that plan's Revision 2). Do not reprove them.

```lean
theorem not_holds_of_contradictingConstantConstraints_ne_nil {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
    ¬ ∀ c ∈ constraints, c.Holds x

theorem variableConstraints_holds_iff {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
    (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
      ↔ (∀ c ∈ constraints, c.Holds x)

theorem mem_lhs_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} {v : Var}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : ∃ c' ∈ constraints, v ∈ c'.lhs
```

They are used in three places only: `phaseOneStart_ok` and
`phaseOneStart_spec` (the end of Part A) and
`findFeasibleSolutionReserving_none` (Part C). Everything else can be written
before `proof/simplify-system` is underneath. In the scratch file the three
are the fields of a hypothesis `SimplifyFacts` (`:@L:SimplifyFacts@`).

From `proof/simplex-pivot`: `simplexPivot_optimal`, `simplexPivot_unbounded`,
`simplexPivot_error`, `pivot_feasible_of_constant_eq_zero`, and
`Proofs/Feasible.lean`.

## Definitions

### On the reading path of later theorems: fixed by this plan

`Proofs/PhaseOneDefs.lean`. Use exactly these, or stop and say why not.

```lean
/-- `y` is non-negative at every variable and satisfies every constraint: a
solution of the problem phase one is given. -/
@@NonnegSolution@@

/-- What phase one promises about the `FeasibleSystem` it returns for the
constraints `cs` and the reserved ids `reserved`. -/
@@FeasibleSystem.Represents@@
```

`fs.Represents reserved cs` is what phase two and the assembly cite. Field by
field:

- `feasible`: `simplexPivot` may be started on the dictionary once an
  objective row is inserted.
- `objective_not_key`: no row reads the objective variable. With `feasible`
  this is what `Dict.Feasible.insert_objective` (Part 0) asks of the old rows.
- `fresh`: no id of `cs` or of `reserved` is a slack variable, an artificial
  variable or the objective variable. An objective whose keys are ids of `cs`
  or of `reserved` therefore mentions none of them.
- `artificial_not_mem`, `artificial_not_key`: the artificial variables are
  gone from the dictionary, as basic variables and as keys.
- `extend`: every solution of the problem is, on the ids that are not fresh, a
  feasible point of the dictionary without its objective row.
- `restrict`: every feasible point of the dictionary without its objective row
  satisfies the constraints.

### The interface between Part A and Part B: fixed by this plan

```lean
/-- Everything `runPhaseOne` computes before it looks at the artificial
variables: the start dictionary without an objective row, the slack and
artificial variables, and the id of the objective variable. -/
@@phaseOneStart@@

/-- The rest of `runPhaseOne`, from the start state. -/
@@phaseOneFinish@@

/-- What the first half of `runPhaseOne` establishes about its start state. -/
@@IsPhaseOneStart@@
```

`phaseOneStart` and `phaseOneFinish` are the text of `runPhaseOne`
(`Solver/TwoPhase.lean:300-359`) cut at the `if`; `runPhaseOne_eq` below is
the proof that nothing was changed. They are definitions in a proof file, not
edits to the solver.

`IsPhaseOneStart` differs from `Represents` in three ways, each because the
artificial variables are still there: they are basic (`artificial_mem`); a
point must have them at 0 for `restrict`, and `extend` gives such a point; and
the dictionary has no objective row at all (`objective_not_mem`), so it is
used as it is, not with the row erased.

### Helper definitions

Named in the statements below. The implementor may change their form or
names, and says so in the report.

```lean
-- Part B
@@stripRows@@

@@phase1System@@

@@RemoveInv@@

-- Part A
@@IsStd@@

@@WellShaped@@

@@artCoeff@@

@@IsRow@@

@@dictRow@@

@@SlackCompat@@

@@RowCompat@@

@@tableauOf@@
```

### Design decisions, all deliberate

- **Non-negative everywhere.** `NonnegSolution` asks `0 ≤ y v` at every
  variable. The transforms branch states its results with `FeasibleNonneg`,
  which asks it only at the mentioned variables. The two meet through three
  lemmas that the transforms plan already assigns to its `Proofs/Nonneg.lean`
  (`feasibleNonneg_of_nonneg`, `FeasibleNonneg.exists_nonneg`,
  `exists_feasibleNonneg_iff`): a `NonnegSolution` is a `FeasibleNonneg` point
  for any objectives, and a `FeasibleNonneg` point becomes a `NonnegSolution`
  by setting the unmentioned variables to 0. `NonnegSolution cs y'` unfolds to
  the first two conjuncts of `FeasibleNonneg.exists_nonneg`. So "no
  `NonnegSolution`" is "no `FeasibleNonneg` point", and this branch does not
  import `Nonneg.lean`.
- **The correspondence is about the dictionary without its objective row.**
  With artificial variables the returned dictionary still holds the phase-one
  objective row under `fs.objectiveVar`; without them it has no such row
  (`findFeasibleSolutionReserving_objective_mem_iff`). Phase two inserts its
  own row over it either way. `extend` and `restrict` therefore speak of
  `fs.dict.erase fs.objectiveVar`, and
  `Dict.sat_insert_iff` (Part 0) turns a solution of
  `fs.dict.insert fs.objectiveVar row` into one of it.
- **`restrict` gives the constraints, not a `NonnegSolution`.** A feasible
  point of a dictionary may be negative at the objective variable. The
  constraints do not mention it (`fresh`), so the caller can change it there.
- **Agreement off the fresh ids.** `extend` says `x v = y v` for every `v`
  that is not a slack variable, an artificial variable or the objective
  variable. With `fresh`, an objective over ids of `cs` and `reserved` has the
  same value at `x` and at `y`.
- **Ids by bounds.** Inside Part A freshness is carried as "every key is at
  most the current state"; the lists of slack and artificial variables appear
  only in the final statement.

## Theorems

Section variables used below, all implicit: `fuel : Nat`,
`reserved : TreeSet Var`, `cs : List PolyConstraint`,
`start fs : FeasibleSystem`, `d : Dict`, `z v : Var`, `row : DictValue`,
`x : Assignment`, `arts : List Var`.

### Part 0. Library additions

`Proofs/LinearExpr.lean`. The transforms plan adds the same lemma, in a new
last section "Constraints, objectives and feasibility". Use its statement and
that section; whichever branch is linearised second drops its copy.

```lean
theorem holds_congr (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x ↔ c.Holds y
```

`Proofs/Dict.lean`, a new section "`Sat` and `WellFormed` under `insert` and
`erase`", and two lemmas in the `DictValue.value` and `extend` sections:

```lean
@@Dict.sat_insert_iff@@

@@Dict.sat_erase_iff@@

@@Dict.Sat.erase@@

@@Dict.sat_erase_of_not_mem@@

@@Dict.WellFormed.erase@@

/-- The new row must not mention a basic variable or its own variable, and no
old row may mention the new variable. -/
@@Dict.WellFormed.insert@@

@@DictValue.value_update_of_coeff_eq_zero@@

/-- Setting a variable that the dictionary neither has nor reads to the value
of a row: a solution of the dictionary with that row inserted. -/
@@Dict.sat_insert_update@@
```

`Proofs/Feasible.lean`:

```lean
@@Dict.Feasible.erase@@

/-- The objective row has no sign condition. -/
@@Dict.Feasible.insert_objective@@
```

`Proofs/ExceptLemmas.lean`, section `FoldlM`, after `foldlM_eq_ok_of_forall`:

```lean
/-- Introduction with an invariant and a goal per element: if from every state
that satisfies `P` the step on `x` answers, keeps `P`, reaches `Q x`, and
keeps `Q y` for every `y`, then the fold answers, its result satisfies `P`,
and `Q x` holds of it for every `x` of the list. -/
@@foldlM_eq_ok_of_forall_mem@@
```

This replaces `foldlM_eq_ok_forall_mem`, the lemma the fuel review deferred to
this branch. That lemma has no invariant, and the fold of `removeBasic` needs
the invariant to reach its per-element goal, so it does not fit. It is proved
in scratch for the record (`:@L:foldlM_eq_ok_forall_mem@`) and is not a
deliverable.

`Proofs/MapLemmas.lean`:

```lean
/-- A symmetric relation that holds pairwise holds between any two different
elements of the list. -/
@@pairwise_forall_mem@@

/-- Membership in a set built from a list. -/
@@mem_ofList_iff@@

/-- The id after a list of ids that are all above `k`: at least `k`, and at
least every id of the list. This is how `runPhaseOne` computes its next id. -/
@@max?_getD_bounds@@
```

### Defs. `Proofs/PhaseOneDefs.lean`

```lean
/-- `runPhaseOne` is its two halves. -/
@@runPhaseOne_eq@@

/-- A represented system has a solution: the basic solution of the dictionary
without its objective row. This is `Sound.feasible`. -/
@@FeasibleSystem.Represents.exists_nonnegSolution@@
```

### Part A. The first half establishes the interface (`Proofs/PhaseOneStart.lean`)

**A1. One constraint to one equation** (`toStandardEquation`).

```lean
@@toStandardEquation_cases@@

@@toStandardEquation_state@@

@@IsStd.shape@@

/-- From the equation back to the constraint. -/
@@IsStd.holds_of_holds@@

/-- From the constraint to the equation: a non-negative slack value. -/
@@toStandardEquation_holds@@
```

**A2. One equation to one tableau row** (`toTableauRow`).

```lean
@@IsStd.wellShaped@@

@@WellShaped.holds_iff@@

/-- The two outcomes on a well-shaped equation. In particular `toTableauRow`
does not throw on one: its three `.impossible` sites are not reached. -/
@@toTableauRow_cases@@

@@IsRow.facts@@
```

**A3. One tableau row to one dictionary row** (`tableauInDictionaryForm`).

```lean
@@getElem?_tableauInDictionaryForm@@

@@value_dictRow_iff@@

@@coeff_dictRow_eq_zero@@
```

**A4. The lists.** Three inductions on the list with the state generalised
for `mapAccumL`, three for `mapAccumLM`.

```lean
@@stdForm_facts@@

@@stdForm_extend@@

@@tableauRows_ok@@

@@tableauRows_facts@@

@@tableauRows_pairwise@@

@@RowCompat.symm@@

/-- The rows of the tableau are the built rows. Without the two hypotheses
`TreeMap.ofList` could drop a row whose key repeats. -/
@@getElem?_tableauOf@@
```

**A5. The start state.**

```lean
@@le_maxVar@@

@@systemInStandardForm_eq@@

@@systemWithArtificialVars_eq_ok@@

@@phaseOneStart_eq_ok@@

/-- The first half of `runPhaseOne` answers. -/
theorem phaseOneStart_ok (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start

/-- **The first half of `runPhaseOne` establishes the interface.** -/
theorem phaseOneStart_spec {start : FeasibleSystem}
    (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start
```

In scratch these two take `(S : SimplifyFacts)` as a first argument
(`:@L:phaseOneStart_ok@`, `:@L:phaseOneStart_spec@`).

### Part B. The second half, from the interface (`Proofs/PhaseOneFinish.lean`)

**B1. The key-stripping map.** `stripRows ks d` is by `rfl` the map
`runPhaseOne` and `removeArtificialBasics` apply
(`Solver/TwoPhase.lean:204-205`, `:337-338`).

```lean
@@getElem?_stripRows@@

@@mem_stripRows@@

@@Dict.WellFormed.stripRows@@

@@Dict.Feasible.stripRows@@

/-- At an assignment that is 0 on the removed keys, stripping changes no
equation. -/
@@sat_stripRows_iff@@
```

**B2. The phase-one objective row.**

```lean
@@mem_toList_restrictKeys_ofList@@

/-- **At every solution, the objective row is minus the sum of the artificial
variables.** It needs every artificial variable to be basic, so that no row
mentions one. -/
@@value_createArtificialObjectiveRow@@

@@coeff_createArtificialObjectiveRow_eq_zero@@
```

**B3. The start dictionary with its objective row.**

```lean
@@IsPhaseOneStart.feasible_phase1System@@

@@IsPhaseOneStart.sat_phase1System_iff@@

@@IsPhaseOneStart.objective_eq@@

@@IsPhaseOneStart.objective_nonpos@@

@@IsPhaseOneStart.artificial_eq_zero@@

@@IsPhaseOneStart.objective_eq_zero@@

@@IsPhaseOneStart.exists_feasiblePoint@@
```

**B4. The verdict.**

```lean
/-- Read off the constant of the objective row of the dictionary `simplexPivot`
returned: it is at most 0; if negative there is no solution; if 0 the fold of
`removeBasic` may start. -/
@@IsPhaseOneStart.verdict@@

/-- Phase one cannot be unbounded. -/
@@IsPhaseOneStart.not_unbounded@@
```

**B5. `removeBasic` and its fold.**

```lean
@@removeBasic_select_some@@

@@removeBasic_select_none@@

/-- **One step.** From a state that satisfies the invariant, `removeBasic` on
an artificial variable does not throw, keeps the invariant, leaves that
variable non-basic, and makes no artificial variable basic. -/
@@removeBasic_step@@

@@foldlM_removeBasic@@
```

**B6. The returned system.**

```lean
@@IsPhaseOneStart.represents_of_isEmpty@@

@@IsPhaseOneStart.represents_of_removeInv@@
```

**B7. `phaseOneFinish`.**

```lean
@@removeArtificialBasics_eq@@

@@phaseOneFinish_of_some@@

@@phaseOneFinish_eq_some@@

@@phaseOneFinish_some@@

@@phaseOneFinish_objective_mem_iff@@

@@phaseOneFinish_none@@

@@phaseOneFinish_error@@
```

### Part C. The whole of phase one (`Proofs/PhaseOne.lean`)

In scratch these take the hypotheses `(S : SimplifyFacts)` and
`(A : StartFacts)`, or are named `main_*` (`:@L:runPhaseOne_some@` to
`:@L:findFeasibleSolutionReserving_error@`, `:@L:main_none@`). The
deliverables have neither:

```lean
theorem runPhaseOne_some (hcs : contradictingConstantConstraints cs = []) {fs : FeasibleSystem}
    (h : runPhaseOne fuel reserved cs = .ok (some fs)) : fs.Represents reserved cs

theorem runPhaseOne_none (hcs : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reserved cs = .ok none) (y : Assignment) : ¬ NonnegSolution cs y

theorem runPhaseOne_error (hcs : contradictingConstantConstraints cs = []) {err : SolverError}
    (h : runPhaseOne fuel reserved cs = .error err) : err = .outOfFuel

@@findFeasibleSolutionReserving_eq_of_nil@@

@@findFeasibleSolutionReserving_eq_of_ne_nil@@

/-- **"Infeasible" is true.** -/
theorem findFeasibleSolutionReserving_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y

/-- **"Feasible" comes with a represented system.** -/
theorem findFeasibleSolutionReserving_some {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs

/-- The returned dictionary has a row for the objective variable exactly when
there are artificial variables. -/
theorem findFeasibleSolutionReserving_objective_mem_iff {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ []

/-- **The only error of phase one is running out of fuel.** -/
theorem findFeasibleSolutionReserving_error {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel
```

and the same four for `findFeasibleSolution fuel cs`, with `reserved := ∅`
(`findFeasibleSolution fuel = findFeasibleSolutionReserving fuel ∅` by `rfl`).

`findFeasibleSolutionReserving_error` covers every `.impossible` site on phase
one's paths, which is all nine of the table in
`docs/process/termination-spec/review-round1.md`: the three of
`toTableauRow`; "objective row missing after phase one"; "objective RHS is
positive"; `removeBasic`'s "artificial basic variable is nonzero"; the two of
`pivot`, as called by `removeBasic`; and, through `simplexPivot_error`, the
two of `pivot` and the one of `simplexPivot` inside the phase-one run. The
sites of `pivot` and `simplexPivot` are shared with phase two, which has to
exclude them on its own path with `simplexPivot_error`.

## The route

How each part goes in scratch. A different route is allowed if cleaner; say so
in the report.

**Part A.** Everything is derived from two membership-level descriptions of
the lists, never from positions.

- `stdForm_facts`: by induction on the constraints with the start state `n`
  generalised, using `mapAccumL_cons`. The hypothesis "every key is at most
  `n`" is what makes a new slack id fresh. The fourth conjunct,
  `Pairwise SlackCompat`, is proved in the same induction because it needs the
  bounds of the tail.
- `stdForm_extend`: the same induction with the assignment generalised too.
  The head's slack value is set first; the induction hypothesis is applied to
  the updated assignment, which still satisfies the tail because the tail does
  not mention the head's slack variable.
- `tableauRows_facts`, `tableauRows_pairwise`: by induction on the equations
  with `mapAccumLM_cons_eq_ok`. `RowCompat` is the fact that carries
  everything about distinct ids: a row has its own basic variable as a key, so
  `RowCompat t t'` gives `t.1 ≠ t'.1` (the keys of `TreeMap.ofList` are
  distinct, so no row is dropped), and it is literally what `WellFormed` of
  the start dictionary asks.
- `phaseOneStart_spec`: `phaseOneStart_eq_ok`, then name the pieces with
  `generalize` (`n₀`, `V`, `eqs`, `n₁`, `zp`) before using them. Without the
  `generalize` the terms are too large to read and `rw` is slow. Then one
  short bullet per field of `IsPhaseOneStart` (`:@L:phaseOneStart_spec@`).

**Part B.**

- The objective row: unfold `createArtificialObjectiveRow` once, in
  `value_createArtificialObjectiveRow` and
  `coeff_createArtificialObjectiveRow_eq_zero`, and go through
  `evalLinear_foldVarLitMap`, `sum_map_add`, `sum_map_neg`. The sum is over
  `(restrictKeys d (TreeSet.ofList arts)).toList`, as the solver computes it;
  no permutation argument is needed, because the verdict only asks whether a
  sum of non-negative terms is 0 (`sum_map_eq_zero_iff_of_nonneg`).
- The verdict is `simplexPivot_optimal` and the lemmas of B3
  (`docs/process/proof-simplex-pivot/review-scratch/Consumers.lean` is the
  same argument with the identity as a hypothesis).
- `removeBasic_step`: `unfold` once and follow its three branches. The
  nonzero-constant branch is excluded by the invariant. The erased row holds
  at every point with the artificial variables at 0, by
  `removeBasic_select_none`; that is why erasing loses no solution and gains
  none. The pivot is `pivot_feasible_of_constant_eq_zero` and
  `pivot_sat_iff_of_wellFormed`.
- `represents_of_removeInv`, field `restrict`, is the one long proof (60
  lines): from a feasible point `x` of the stripped dictionary build `x₁` by
  setting the artificial variables to 0 and the objective variable to the
  value of its unstripped row, show `x₁` solves the fold's last state, go back
  through the fold, `simplexPivot` and the insert to the start dictionary,
  apply `IsPhaseOneStart.restrict`, and return to `x` with `holds_congr` and
  `fresh`.
- `phaseOneFinish_of_some` evaluates `phaseOneFinish` once; the four theorems
  of B7 then do not unfold it in the artificial case.

**Things the scratch work ran into.**

- `runPhaseOne_eq` is `unfold runPhaseOne phaseOneStart`, `dsimp only`, then
  `cases` on the result of `systemWithArtificialVars`; each case is `rfl`.
- A lookup `(d.insert …)[v]?` with `simp` and a membership hypothesis in
  context hits core's `getElem?_pos` (the lemma-library review, finding 1).
  Use `rw [TreeMap.getElem?_insert]` and `simp only`.
- `nomatch h` inside an anonymous constructor swallows the following comma;
  write `(nomatch h)`.
- After `rw [hd, ok_bind]` on `removeArtificialBasics_eq` the next step is a
  `pure`, not an `.ok`: `rw [pure_eq, ok_bind]`.
- `decide` does not prove `(-1 : Rat)⁻¹ = -1`; use
  `Rat.inv_eq_of_mul_eq_one`.
- The pattern-matching lambdas of `systemWithArtificialVars`
  (`fun (rowVar, _, row) => (rowVar, row)`) are equal to the projection forms
  used here (`fun t => (t.1, t.2.2)`) by `rfl`; `systemWithArtificialVars_eq_ok`
  is where that is used, and nothing after it sees the pattern form.

## Rules

As on the other proof branches: Lean 4.36.0, core and `Std` only (no Mathlib
without the orchestrator's decision); no `sorry`, `axiom`, `native_decide`,
`unsafe`, `partial`; `#print axioms` of every theorem shows at most `propext`,
`Classical.choice`, `Quot.sound`; no warnings; `set_option autoImplicit false`
in every new file; a module doc per file in the style of `Proofs/Dict.lean`
and a doc comment on every definition and theorem saying what it is for;
`simp only [...]` and named lemmas, no bare `simp`; `Rat` arithmetic by
`grind` or a named `Rat.*` lemma; no unfolding of `evalLinear`, `Dict.Sat`,
`Dict.Feasible` or a `Util` stand-in outside the lemmas that are about them.
A missing general lemma goes into the library file where it belongs and is
listed in the report.

Statements may be adjusted in form but not weakened; every adjustment and its
reason goes in the report. The scratch file is in scratch style (bare `simp`,
`grind` on non-arithmetic goals, `classical`); turning it into library style
is the work.

Two uses of classical logic are expected and fine: `phaseOneStart_spec`
(field `extend`) splits on whether a variable is a slack variable, and the
standard axioms already include `Classical.choice`.

## Out of scope

Phase two (`optimizeFeasibleSystem`, `phase2ObjectiveRow`, `displayResults`);
the transforms; the assembly into `Sound`; termination. The bridge between
`NonnegSolution` and `FeasibleNonneg` (it is in the transforms plan).
`foldlM_eq_ok_forall_mem`.

Part 6 of the scratch file (`:@L:consumer_feasible@` onwards) is a consumer
check, not a deliverable: from `fs.Represents reserved cs` and three facts
about a phase-two objective row taken as hypotheses, it derives that the
phase-two start dictionary is `Feasible`, that "optimal" gives a point that
satisfies `cs` and is at least as good as every `NonnegSolution`, and that
"unbounded" gives points that satisfy `cs` with arbitrarily large objective
value. The phase-two plan can start from it.

## Verification and report

Clean-directory `nix develop -c lake build` and `lake build Test`, no errors
or warnings; whole-word grep for the banned words in `Linear/`;
`#print axioms` for every new theorem in
`docs/process/proof-phase-one/axioms.out`; a statements check in the manner of
`docs/process/proof-simplex-pivot/impl-check/Statements.lean`.

Report (`docs/process/proof-phase-one/report.md`): every definition and
theorem with its final statement; deviations; lemmas added to the library;
what was hard; build results. No git writes.

## What is proved in scratch

Everything above. `scratch/All.lean` is assembled from `Part0.lean` and
`Part1.lean.in` to `Part6.lean.in` by `scratch/assemble.py` (scratch files
cannot import one another):

    python3 docs/process/proof-phase-one/scratch/assemble.py
    nix develop -c lake env lean docs/process/proof-phase-one/scratch/All.lean

It compiles in about two seconds with no errors and no warnings, and prints
five `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`:
`main_none`, `main_some`, `main_error` (the three main theorems from
`SimplifyFacts` alone), `FeasibleSystem.Represents.exists_nonnegSolution` and
`runPhaseOne_eq`.

Not proved in scratch: the four corollaries for `findFeasibleSolution` (each
is its `Reserving` theorem at `∅`), and `holds_congr` in the transforms plan's
form (the scratch has it with implicit arguments as
`PolyConstraint.holds_congr`).
