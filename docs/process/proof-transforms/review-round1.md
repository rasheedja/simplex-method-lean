Reviewed commit: c3f0752

# Implementation review, round 1: `proof/transforms`

**Verdict: approve.**

The definitions are the agreed ones, every agreed statement is in the library
at least as strong as written, nothing is cheated, and `Sound (solve fuel)`
follows from the library theorems and `PhaseShape` without difficulty. Four
nits, none of which blocks the merge.

| # | Severity | Finding |
|---|---|---|
| 1 | nit | `Nonneg.lean` module doc: two sentences are not true as written |
| 2 | nit | `Preprocess.lean`: two `simp only [*, …]`, the only wildcard lists in `Linear/` |
| 3 | nit | `Nonneg.lean`: the bridge has no one-step lemma for "infeasible" (the one lemma I would add after redoing the assembly) |
| 4 | nit | `Transforms.lean` module doc: "Contents" leaves out one section |

No must-fix and no should-fix.

## Evidence

All in `docs/process/proof-transforms/impl-review-scratch/`. Run from the
worktree root with `nix develop -c lake env lean <file>`, after
`nix develop -c lake build`.

| File | Contents | Result |
|---|---|---|
| `compare.py` | the Lean blocks of `plan.md` and `plan-review-round1.md` against the library and against `impl-check/Statements.lean`, word for word | 15 definitions, 84 theorem statements; see points 1 and 2 |
| `Restate.lean` | the trusted definitions as equations by `rfl`; the main theorems, the 14 theorems with changed binders and the 15 whose binders moved to a `variable` line, typed from the plan and the review and closed with a term naming the library theorem; `#print axioms` of 36 | exit 0, no warning; `Restate.out` |
| `Assembly.lean` | `sound_of_phaseShape` against `import Linear` | exit 0, no warning; standard axioms |
| `Probe.lean`, `Probe2.lean` | ten ways of taking `twoPhaseSimplex` apart, nine of them without `generalize` | all compile; no timeout |
| `Wildcard.lean` | the replacement proposed in finding 2 | exit 0, no output |
| `Proposed.lean` | the lemma proposed in finding 3 | exit 0 |
| `impl-Statements.rerun.out`, `impl-Axioms.rerun.out` | the implementor's two check files, run again | exit 0 and no output; identical to `axioms.out` |
| `time-*.out` | `lean` on each of the three new files | see point 5 |

Also done, with nothing kept in the repository: a clean build of
`git archive HEAD` in a temporary directory (`lake build`: 42 jobs, exit 0, no
warning; `lake build Test`: 18 jobs, exit 0, no warning), and three mutations
of `Preprocess.lean` in that copy (the conclusion of `feasible_decode` without
`decode`; `Block.shiftUpper` without its row; `ts ++ T` for `T ++ ts` in
`GenInv.step`). Each mutation fails to compile, so the proofs are being
checked.

Nothing outside `impl-review-scratch/` and this file was written. No git
write.

## Findings

### 1. `Nonneg.lean` module doc: two sentences (nit)

`Linear/Simplex/Proofs/Nonneg.lean:45-46`:

> The last four lemmas of this file carry one form to the other, in both
> directions. The assembly uses them; the phases need not import this file.

- The last four lemmas of the file are `FeasibleNonneg.of_objs`,
  `FeasibleNonneg.exists_nonneg`, `isOptimalNonneg_of_forall_nonneg` and
  `isUnboundedNonneg_of_forall_exists_nonneg`. `of_objs` does not go between
  the two forms, and `feasibleNonneg_of_nonneg` and
  `feasibleNonneg_of_nonneg_of_ne`, which do, are not among the four. The
  assembly uses five lemmas of the section (`Assembly.lean`): all but
  `of_objs`.
- "The phases need not import this file" contradicts line 58 of the same doc,
  "`mem_collectAllVars` … The phases use it with no objectives": the lemma is
  in this file.

**Change.** Replace the two sentences by:

> The lemmas of the last section carry one form to the other, in both
> directions. The assembly uses them; the phases need this file for
> `mem_collectAllVars` at most.

### 2. Two `simp only [*, ↓reduceIte]` (nit)

`Linear/Simplex/Proofs/Preprocess.lean:884` (`isOptimal_decode`) and `:901`
(`isUnbounded_of_preprocess`) end in

    split at hbest <;> simp only [*, ↓reduceIte] <;> grind

The `*` stands for the unnamed hypothesis `split` introduces, but it hands
`simp` every hypothesis in context, the `preprocess` equation and `hagree`
included. The plan's rule is "`simp only [...]` and named lemmas", and the
report says "with an explicit list throughout". These are the only two
wildcard lists in `Linear/` (`git grep 'simp only \[\*'` on
`proof/simplify-system` finds none).

**Change.** Name the case; both lines compile in `Wildcard.lean` with the rest
of each proof unchanged:

    -- isOptimal_decode, line 884
    by_cases hmax : isMax obj = true <;> simp only [hmax, ↓reduceIte] at hbest ⊢ <;> grind

    -- isUnbounded_of_preprocess, line 901
    by_cases hmax : isMax obj = true <;> simp only [hmax, ↓reduceIte] at hbeat ⊢ <;> grind

### 3. The bridge has no one-step lemma for "infeasible" (nit)

This is the answer to "the exact lemma you would add" of brief point 4. The
assembly does not need it.

The bridge of `Nonneg.lean` gives "optimal" and "unbounded" a lemma that is
applied in one step (`isOptimalNonneg_of_forall_nonneg`,
`isUnboundedNonneg_of_forall_exists_nonneg`). For "infeasible" the section doc
(`Nonneg.lean:209-210`) points to `FeasibleNonneg.exists_nonneg`, an `∃` the
consumer takes apart (`Assembly.lean`, `not_feasibleNonneg_of_none`: two
lines).

**Change.** Add after `FeasibleNonneg.exists_nonneg`, inside the same section
(compiled in this form in `Proposed.lean`):

```lean
/-- Infeasible: if no assignment that is non-negative at every variable
satisfies the constraints, there is no `FeasibleNonneg` point, whatever the
objectives. -/
theorem not_feasibleNonneg_of_forall_nonneg
    (h : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → ¬ ∀ c ∈ cs, c.Holds y') :
    ¬ FeasibleNonneg objs cs y := fun hy =>
  let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
  h y' h0 hcs
```

and in the section doc replace "there is no `FeasibleNonneg` point:
`FeasibleNonneg.exists_nonneg`" by "there is no `FeasibleNonneg` point:
`not_feasibleNonneg_of_forall_nonneg`", with one more name in the module doc's
"Contents" bullet. `Sound.infeasible` is then
`not_feasible_of_preprocess h (fun _ => not_feasibleNonneg_of_forall_nonneg hnone) x`.

### 4. `Transforms.lean` "Contents" leaves out a section (nit)

`Linear/Simplex/Proofs/Transforms.lean:66-74` lists six items; the file has a
seventh section, "Freshness, read as coefficients" (lines 378-398), between
"One constraint" and "One transform".

**Change.** After the bullet "One constraint under `shift`, `split` and
`fix`." add:

> * Freshness read as coefficients: `coeff_objective_of_not_mentions`,
>   `coeff_lhs_of_not_mentions`.

## 1. Definitions

**Exactly as agreed.**

- `compare.py`: of the 15 definitions in the plan's Lean blocks, 14 are in the
  library word for word, doc comment included (`FeasibleNonneg`,
  `IsOptimalNonneg`, `IsUnboundedNonneg`, `VarTransform.decode`, `decode`,
  `transformObjectives`, `transformConstraints`, `VarTransform.Fresh`,
  `FreshFor`, `VarTransform.BoundHolds`, `BoundsHold`, `VarTransform.encode`,
  `encode`, `GenInv` with its nine field comments). The fifteenth, `Block`,
  has the plan's seven constructors word for word and the plan's doc comment
  plus the sentence Revision 2 item 5 asks for.
- `Restate.lean` Part 1 states `FeasibleNonneg`, `IsOptimalNonneg`,
  `IsUnboundedNonneg`, the four cases of `VarTransform.decode`, `decode`,
  `FreshFor`, the four cases of `Fresh`, `transformObjectives`,
  `transformConstraints`, `encode` and its cases as equations, each by `rfl`.
- No name of the solver or the specification is shadowed: the three files
  define only these 15 names, and contain no `instance`, `notation`, `macro`,
  `attribute`, `local` or `private`, and no `set_option` other than
  `autoImplicit false`.

**Doc comments**, each read against the solver:

| Definition | Claim | True? |
|---|---|---|
| `decode` | "in the order `unapplyTransformsToVarMap` uses" | yes: both are a `foldl` over the same list (`TwoPhase.lean:629`; `Restate.lean`) |
| `FeasibleNonneg`, `IsOptimalNonneg`, `IsUnboundedNonneg` | "`Feasible` / `IsOptimal` / `IsUnbounded` for a problem in which every variable is non-negative" | yes, and proved: the three `…_iff_…Nonneg` lemmas |
| `FreshFor` | each transform is fresh for "the problem after the transforms behind it in the list" | yes: `transformObjectives ts`, `transformConstraints ts` for the tail `ts` |
| `Block` | the shapes of `getTransform`; `[0, 0]` has `fix`, `upper` and `shiftUpper`; `block_getTransform` gives the one the code picks | yes: `fix 0`, `upper 0` and `shiftUpper 0 0` all typecheck for that domain; `block_getTransform` is proved against `getTransform` |
| `GenInv` | nine field comments | each says what its field states |
| `encode` | "Only the existence proof (`GenInv.exists_decode_eq`) uses it" | yes: apart from its two equations it occurs in three `Block` lemmas and in that case of `GenInv.step`, nowhere else |
| `encode` | "The order does not matter for the lists `preprocess` builds" | true by inspection (a transform writes fresh ids only and reads original ids only); proved nowhere, and nothing depends on it |

The module docs are true apart from findings 1 and 4. I checked in particular
the claim of `Preprocess.lean:49-53` that the main theorems fail for another
variable set: an unmentioned variable with an empty domain gets the block
`upper` or `shiftUpper`, whose row has no non-negative solution.

## 2. Statements

**Every deliverable is present, none weaker, no hypothesis added.**

- `impl-check/Statements.lean` compiles (exit 0, no output). I did not take
  its statements on trust: `compare.py` finds 79 of the 84 theorem statements
  of the plan's and the review's Lean blocks in it word for word. The five
  others are `lt_max?_getD_succ`, which Revision 2 replaces, and the four
  bridge lemmas, which it has with the reviewer's `variable` line. I restated
  those four from the review's text (`Restate.lean` Part 2).
- The 18 statements the plan gives in prose (eight stand-in lemmas, four
  `applyTransformToObjective_*`, `decode_nil`, `decode_cons`,
  `transformConstraints_nil`, `transformObjectives_nil`, `encode_nil`,
  `encode_cons`) I read in the source: each is the equation described.
  79 + 4 + 18 = 101, the report's count.
- **The main theorems** (`Restate.lean` Part 2): `not_feasible_of_preprocess`,
  `feasible_decode`, `value_decode_preprocess`,
  `exists_feasibleNonneg_decode_eq`, `assignmentOf_unapplyTransformsToVarMap`,
  `mentions_of_mentions_preprocess`, `lowerBound_of_mentions_preprocess`,
  `of_mem_zip_preprocess`, `isOptimal_decode`, `isUnbounded_of_preprocess`,
  `postprocess_optimal`, `postprocess_eq_optimal`, `postprocess_unbounded`,
  `length_of_preprocess`, the four bridge lemmas, `mem_collectAllVars`. Each
  is typed from the plan or the review with all binders written out and closed
  by `library_theorem args`, a term with no tactic.
- **The 14 theorems with different binders** (`Restate.lean` Part 3): each
  written statement is closed by the library theorem applied to the written
  hypotheses, each once. The differences are as the report lists them:
  arguments that became implicit, and in one theorem
  (`holds_applyTransformToConstraints`) `hfresh` before `y`. Same hypotheses,
  same conclusions.
- **15 further theorems are not word for word in the library** because their
  implicit binders moved to a `variable` line (the `Nonneg.lean` lemmas and
  the two `coeff_…_of_not_mentions`). The report does not list these, rightly:
  `Restate.lean` Part 4 checks with `@name` that the binders are the written
  ones in the written order and that no unused section variable was picked up
  (for example the `y` of the bridge section in
  `isUnboundedNonneg_of_forall_exists_nonneg`).
- Revision 2 item by item: the four bridge lemmas in `Nonneg.lean`;
  `length_of_preprocess` and `postprocess_eq_optimal` next to
  `postprocess_optimal`; `mem_collectAllVars` in `Nonneg.lean`, which imports
  `Solver/TwoPhase` and `LinearExpr`; `le_max?_getD` in place of
  `lt_max?_getD_succ`, with `Nat.lt_succ_of_le` at the three call sites; the
  `MapLemmas` section under the agreed title after "`keysSet` and `unions`",
  with one "Contents" bullet; `mem_zip_map` in `Preprocess.lean`; four lemmas
  and one "Contents" bullet in `LinearExpr.lean`; the three congruences in
  `Nonneg.lean`; the `Block` sentence; no item 9; no `PhaseSpec` or
  `PhaseShape` in the library. `feasibleNonneg_of_nonneg_of_ne` has the
  argument order `hz hcs h0` of round 2.
- The hypothesis `h` of the main theorems is met by `rfl` (`Restate.lean`
  Part 5), so none of them is vacuous.

## 3. No cheating

- Whole-word grep in `Linear/` and `Linear.lean` for `sorry`, `axiom`,
  `native_decide`, `unsafe`, `partial`, and also `admit`, `implemented_by`,
  `extern`, `opaque`, `csimp`: no hit.
- `git diff --numstat proof/simplify-system...HEAD`: outside `docs/` six files
  change, all additions, no deleted line:
  the three new files, 30 lines in `MapLemmas.lean` (one "Contents" bullet and
  the new section), 48 in `LinearExpr.lean` (one bullet and the new last
  section), three imports in `Linear.lean`. The rest of the commit is under
  `docs/process/proof-transforms/`.
- `#print axioms` of my sample of 36 (the main theorems, the three `iff`
  lemmas, the bridge, `GenInv.step`, `genInv_preprocess`,
  `block_getTransform`, six lemmas about blocks, lists and maps, the six
  library additions): 35 give
  `[propext, Classical.choice, Quot.sound]`, `block_getTransform` gives
  `[propext, Quot.sound]`. The implementor's completeness walk over every
  declaration of the five modules, run again, prints the same 122 lines as
  `axioms.out`.
- No bare `simp`, `simpa`, `omega` or `decide` in the new code; no proof
  unfolds `evalLinear`; `autoImplicit false` in the three files; a doc comment
  on each of the 110 definitions and theorems of the three files.

## 4. The assembly

**It goes through, at the first attempt, and is shorter than against the
scratch file.** `Assembly.lean` proves

```lean
theorem sound_of_phaseShape {Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop}
    (hp : PhaseShape Good) (fuel : Nat) : Sound (solve fuel)
```

against `import Linear`, with the reviewer's `PhaseShape` unchanged and
without the intermediate `PhaseSpec`. Axioms: `propext`, `Classical.choice`,
`Quot.sound`.

| Field of `Sound` | Library theorems used |
|---|---|
| `infeasible` | `not_feasible_of_preprocess`, `FeasibleNonneg.exists_nonneg` |
| `feasible` | `feasible_decode`, `feasibleNonneg_of_nonneg` |
| `objectives` | `length_of_preprocess` (with core `List.map_fst_zip`) |
| `optimal`, `keys` | `postprocess_eq_optimal`, `isOptimalNonneg_of_forall_nonneg`, `feasibleNonneg_of_nonneg_of_ne` |
| `unbounded` | `isUnbounded_of_preprocess`, `isUnboundedNonneg_of_forall_exists_nonneg` |

- The two additions of plan review point 3 do what they were asked for.
  `postprocess_eq_optimal` takes `hm' : r.outcome = .optimal m'` as it stands,
  so the five lines that identified two maps, twice, are gone.
  `length_of_preprocess` replaces `preprocess_eq` and
  `simp [transformObjectives]`; the assembly no longer unfolds any definition
  of this branch.
- Not needed by the assembly: `FeasibleNonneg.of_objs`, `postprocess_optimal`
  (the `∃` form), `postprocess_unbounded` (the impossible cases close by
  `cases` through `postprocess`), `mentions_of_mentions_preprocess`,
  `lowerBound_of_mentions_preprocess`. They are agreed deliverables; no change
  asked.
- The assembly has to supply three things that are not this branch's:
  `twoPhaseSimplex_eq_ok` and `optimizeOne_eq_ok` (copied from the planner's
  Part 6; both compile unchanged against the library), and a proof of
  `PhaseShape`.

**The `whnf` timeout: not reproduced.** The planner met it "leaving the
reserved set as a metavariable against the unfolded `twoPhaseSimplex`" and
avoided it with `generalize hpre : preprocess … = p at h`. I tried nine forms
without `generalize` and one with it; all compile, each of the two files in
about a second:

| Variant | Form |
|---|---|
| A, D | `unfold`, `dsimp only`; all four witnesses left to unification (without and with the conjunct about the reserved set) |
| B, E | the same, the triple given as the three projections, the reserved set left to unification |
| C | with `generalize` (control) |
| F | `twoPhaseSimplex … = (findFeasibleSolutionReserving … >>= …)` with the triple as projections, by `rfl`, no `unfold` |
| G | `unfold` only, no `dsimp`: `bind_eq_ok` on the hypothesis with the `match` still in it |
| H | no `unfold` at all |
| I, J | `Sound.infeasible` directly: `not_feasible_of_preprocess rfl …`, with `tObjs`, `tCs`, `ts` metavariables when `rfl` is elaborated; `h` simplified (I) or untouched (J) |

After `dsimp only` the destructuring `let` of `twoPhaseSimplex` is the three
projections of `preprocess …` (`Probe.out` has the goal), and the library
theorems take `rfl` for their hypothesis `h` in that form. So the equation
form of `h` is not an obstacle, and **I would restate nothing**. I cannot say
which form timed out for the planner; `generalize` remains the safe way and is
what `Assembly.lean` uses.

**The lemma I would add** is finding 3. Nothing else was awkward. Two small
frictions, no change asked: `List.map_fst_zip` wants `objs.length ≤
tObjs.length`, so `length_of_preprocess` is used as
`Nat.le_of_eq (length_of_preprocess hpre).symm`; and `optimal` and `keys`, two
fields with the same hypotheses, each call `postprocess_eq_optimal` and take
one half.

## 5. Quality

- **Organisation.** Three files with the agreed contents and imports
  (`Transforms.lean` does not import `Nonneg.lean`). Each has a module doc
  with definitions, design decisions, contents and conventions, and the
  sections follow the proof: one map, one constraint, one transform, a list, a
  block, the fold, the main theorems, the transport.
- **Names.** Consistent with the library (`holds_…`, `mem_…`, `…_of_…`,
  `Block.…`, `GenInv.…`). `holds_congr` is the plan's name with explicit
  `c x y`; the clash with the phase-one scratch is the orchestrator's, as
  noted in the plan review.
- **Docs.** Findings 1 and 4. Otherwise accurate, and the doc comments say why
  a hypothesis is there (`isOptimal_congr`, `GenInv.step`,
  `evalLinear_splitVarInMap`).
- **`simp` attributes.** The 16 the plan names and no other; each is an
  unconditional equation whose right-hand side is simpler.
  `transformObjectives_cons` and `transformConstraints_cons` are not `simp`,
  as agreed.
- **Robustness.** Finding 2. Otherwise `simp only` with explicit lists, and
  `grind` only as a last step on arithmetic, key membership or id comparisons.
  The `cases h <;> simp only [union of the seven cases]` proofs of the `Block`
  lemmas depend on the linter accepting an entry used in some case only; that
  is how the report describes them, and they are short enough to repair by
  hand.
- **Line length.** 12 lines over 100 characters, the longest 122
  (`mentions_map_subst`, as the plan writes it). The base library has 33 such
  lines, the longest 109. No change asked.
- **Build time.** Clean build of the whole library: 2.8 s wall.
  `Nonneg.lean` 0.3 s, `Transforms.lean` 0.4 s, `Preprocess.lean` 0.5 s.

## Not checked

- `PhaseShape` is a hypothesis. Whether the phases prove it is not part of
  this branch.
- The planner's and reviewer's solver tests (`EdgeCases`, `Fuzz`, `Fuzz2`,
  `Inputs`) were not run again: the solver is unchanged on this branch.
- The 57 theorems that are neither restated in `Restate.lean` Part 2 nor among
  the 29 with changed or moved binders I checked through the text comparison
  and the implementor's `Statements.lean`, not by restating them myself.
