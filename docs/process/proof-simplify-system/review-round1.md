Reviewed commit: 0bd4739

# Review round 1: `proof/simplify-system`

**Verdict: approve.** No must-fix and no should-fix findings. One minor
finding about doc comments and one nit; neither needs a change before the
phase-one branch starts.

Every agreed statement is in the library at least as strong as agreed, with no
added hypothesis. The committed head builds from a clean copy with no errors
and no warnings. The theorems work at the two call sites as the phase-one
proof will use them, and I found nothing missing there.

## Evidence

In `docs/process/proof-simplify-system/review-scratch/`. Run from the worktree
root with `nix develop -c lake env lean <file>`, after `nix develop -c lake build`.

| File | Contents | Result |
|---|---|---|
| `Statements.lean` | every agreed statement restated and closed with the library theorem; the three definitions compared with the agreed ones; axioms of a sample of 10 | no errors; 9 of the sample `[propext, Classical.choice, Quot.sound]`, `mem_mapAccumL_snd` `[propext]` |
| `Usage.lean` | `findFeasibleSolutionReserving ... = .ok r` taken apart; the `rw` test of the filter | no errors; `entry` has the standard axioms |

Nothing outside `review-scratch/` was written in the worktree and no git
writes were made. `lake build` wrote to the git-ignored `.lake/`.

## Findings

### 1. minor: `RelationKind.Rel` and `SummaryOf` are not marked as internal

- **Location:** `Proofs/SimplifySystem.lean:101-108` and `:218-229`.
- **Evidence:** the doc comment of `SummariesInv` calls it "the invariant of
  the fold", and `exists_summaryOf_of_mem` says the later sections do not
  mention it. The doc comments of `RelationKind.Rel` and `SummaryOf` say what
  they are, not that they serve this file only. All three are public names in
  `namespace Linear.Simplex`, and `RelationKind.Rel` sits in the namespace of
  an algorithm type, so `k.Rel` reads like part of `Util.lean`. None of items
  1 to 6 or the corollaries mentions any of the three (`Statements.lean`
  restates them without).
- **Proposed change:** add to the "Conventions" list of the header:
  "`RelationKind.Rel`, `SummaryOf` and `SummariesInv` are definitions for the
  proofs of this file. No main theorem mentions them, and a later file should
  not either." Add "For the proofs of this file only." to the doc comments of
  `RelationKind.Rel` and `SummaryOf`.

### 2. nit: the header shows items 4 and 5 without their binder

- **Location:** `Proofs/SimplifySystem.lean:28-35`.
- **Evidence:** the code block under "The main theorems" prints
  `not_holds_of_contradictingConstantConstraints_ne_nil` and
  `variableConstraints_holds_iff` without `{constraints : List PolyConstraint}`.
  The theorems at `:675` and `:710` have it.
- **Proposed change:** add the binder to the two statements in the header.
  Optional.

## 1. Statements

`Statements.lean` restates each statement from `plan.md` (Revision 2) and
`plan-review-round1.md`, with the binders written there, and closes it with
the library theorem in one step. All close:

- **Items 1 to 6** and the corollary `mem_lhs_of_mem_variableConstraints`.
- **Item 2 is equality of maps.** The statement with the equation's type
  written out, `@Eq (Std.TreeMap Nat Rat compare) c.lhs c'.lhs`, is closed by
  `lhs_rhs_of_mem_simplifySystem`.
- **The two lemmas for one.** `evalLinear_eq_of_constraintKey_eq h x` and
  `rhs_eq_of_constraintKey_eq h` together give the agreed conjunction.
- **The route.** `RelationKind.Rel` equals the agreed relation in each of its
  three cases by `rfl`; `SummaryOf` is equivalent to its three agreed fields;
  `SummariesInv` is the agreed conjunction by `rfl`. The seven route lemmas
  close their statements from round 1.
- **`mem_mapAccumL_snd`** closes at three universes.

Items 1 to 6 mention only definitions from files this branch does not edit
(`simplifySystem`, `Holds`, `isConstantConstraint`, `isContradiction`,
`contradictingConstantConstraints`, `coeff`), so no definition of the new file
can weaken them.

**The filter.** In `Usage.lean` the term is not typed in. It is taken from the
statement of `variableConstraints_holds_iff` by unification, and `rw` with it
at `runPhaseOne fuel reservedVars cs = .ok r` gives:

- after `unfold runPhaseOne; dsimp only`: found, and afterwards
  `simplifySystem cs` no longer occurs in the hypothesis;
- after `simp only [runPhaseOne]`: found;
- after `unfold runPhaseOne` alone: not found;
- control: `simplifySystem cs`, taken the same way from item 1, is found; a
  list that is not in `runPhaseOne` is not.

The doc comment of `variableConstraints_holds_iff` and the section header
above it say the same.

## 2. No cheating

- **Files.** `git diff proof/pivot...HEAD` touches three files outside
  `docs/process/proof-simplify-system/`: `Linear.lean` (one import line),
  `Proofs/MapLemmas.lean` (one hunk of 15 lines at the end of the `mapAccumL`
  section; the header is untouched) and the new file. The working tree equals
  the head apart from untracked review files (`review-brief.md`, this file
  and `review-scratch/`).
- **Words.** Whole-word grep of the new file for `sorry`, `axiom`,
  `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`,
  `macro`, `elab`, `syntax`, `notation`, `instance`, `attribute`, `local`,
  `private`, `omega`, `grind`, `simpa`, `aesop`: no hits. The only
  `set_option` is `autoImplicit false`. There are two `simp only [...]` calls
  (`:216`, `:701`) and no bare `simp`. `Classical` appears twice
  (`Classical.not_not`, `Classical.not_forall`).
- **Clean build.** I exported the head with `git archive` into a directory
  outside the worktree and built there: `lake build` exit 0, 32 jobs;
  `lake build Test` exit 0, 18 jobs; no `warning` or `error` line in the log.
- **Axioms.** My sample of 10 is above. I also reran
  `impl-check/Axioms.lean`: its output is identical to the committed
  `axioms.out` (46 with the three standard axioms, 2 with `propext`, 3 with
  none, and the completeness line over every declaration of the two modules).
- **Counts in the report.** 753 lines, 47 theorems, 2 definitions, 1
  structure: confirmed. Every one has a doc comment.

## 3. Usability

`Usage.lean` proves one theorem, `entry`, from
`findFeasibleSolutionReserving fuel reservedVars cs = .ok r`:

```lean
(r = none ∧ ∀ x, ¬ ∀ c ∈ cs, c.Holds x) ∨
∃ vc maxVar rows,
  (∀ x, (∀ c ∈ vc, c.Holds x) ↔ ∀ c ∈ cs, c.Holds x) ∧
  (∀ c ∈ vc, ∀ v ∈ c.lhs, v ≤ maxVar) ∧
  (∀ v ∈ reservedVars, v ≤ maxVar) ∧
  (∀ c ∈ vc, ∃ v, coeff c.lhs v ≠ 0) ∧
  runPhaseOne.systemWithArtificialVars (runPhaseOne.systemInStandardForm vc maxVar).1
    ((runPhaseOne.systemInStandardForm vc maxVar).2.max?.getD maxVar) = .ok rows
```

The proof is 23 lines, comments included, and went through at the first
attempt.

- **The `_ :: _` branch.** `pure_eq_ok` gives `r = none`, and item 4 takes
  `heq ▸ List.cons_ne_nil _ _`, as its doc comment says.
- **The `[]` branch.** `heq` is the hypothesis of item 5 as it is. After
  `unfold runPhaseOne; dsimp only` the filter occurs at least eight times in
  the hypothesis, so it has to be named first. Stating items 5 and 6 and the
  corollary before the `rw` that names it carries them over to `vc`. Then
  `bind_eq_ok` takes the first step of the `do` block.
- **The chain to `maxVar`** closes from `mem_lhs_of_mem_variableConstraints`
  with two facts from other branches: `mem_collectAllVars` (assigned to
  `proof/transforms`) and "a member of a set is at most `max?.getD 0`" (phase
  one's; three lines from `TreeSet.le_max?_of_mem`). The form of the corollary
  is the right one.

Nothing is missing. One thing is mildly awkward and needs no change: the
corollary and item 6 have all arguments implicit, so stating them ahead of the
`rw` takes `(constraints := cs) (c := c) (v := v)`.

## 4. Quality

- **Internal definitions:** finding 1.
- **Names.** They follow `Proofs/Pivot.lean`: lemmas about a `where`-helper
  are named for the helper (`emitted_zero`, `emitAtKey_snd`, as
  `substitute_constant` there). `mem_simplifySystem` is an implication with a
  `mem_` name; `mem_substitute` in `Pivot.lean` is the precedent, and both doc
  comments say that only this direction holds.
- **Docs.** The header matches the file: its claims about what is not proved,
  about the `unfold` forms and about the two hypotheses all check out. Nit:
  finding 2.
- **Robustness.** `emitAtKey` is unfolded in two `rfl` lemmas only, and the
  `if` of `firstOccurrence` in two lemmas only, so a later change to either
  definition breaks few proofs. `of_mem_emitted` splits on the `if` chain of
  `emitted` with `rename_i`; that is the one proof tied to the shape of a
  definition, and it is where the shape has to be read.
- **The report** is accurate where I checked it: the deviations are changes of
  form, and none weakens a statement.
