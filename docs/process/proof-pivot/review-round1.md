Reviewed commit: 478a784

# Review, round 1: `proof/pivot`

**Verdict: approve.**

There is no must-fix finding. The five definitions are the agreed ones, every
agreed statement is present at least as strongly as agreed, nothing is cheated,
and the heart of the next branch goes through with this library. The report is
accurate on everything I checked.

Four findings, all additive or cosmetic; no existing statement changes:

| # | Severity | Finding |
|---|---|---|
| 1 | should-fix | No lemma about the sign of a row's value: the optimality bound has to unfold `DictValue.value`, which the module doc says a later proof should not do |
| 2 | nit | The two lookup lemmas at the top of `Dict.lean` belong in `MapLemmas.lean`, for any map (the decision the report asks for) |
| 3 | nit | Four lemmas take explicitly arguments that a hypothesis determines, against the convention both files state |
| 4 | nit | `Pivot.lean` says why no lemma is `@[simp]` by pointing to a reason that does not apply to it |

I recommend doing 1 on this branch: it is two lemmas of three lines each, the
proofs exist, and the next branch meets it in its second theorem. 2 touches a
library file, so it can equally be the first item of the next plan.

Evidence is in `docs/process/proof-pivot/review-scratch/`. Each file runs with
`nix develop -c lake env lean <file>` from the worktree root, and gives no
errors and no warnings:

| File | Contents | Output |
|---|---|---|
| `Statements.lean` | the five definitions and every agreed statement, written as agreed and closed by the library theorem; the counterexamples against the main statement | none |
| `Axioms.lean` | `#print axioms` for a sample of 26; my own walk over every constant of the two modules | the 26 lines and a two-line summary |
| `NextStep.lean` | one `simplexPivot` step, the induction on fuel, optimality and unboundedness | none |
| `Proposals.lean` | the lemmas proposed below, proved from the library, and the check behind finding 4 | none |

Nothing tracked was edited and no git writes were made. The builds wrote only
to the git-ignored `.lake/`.

---

## What was checked

### 1. Definitions

`Statements.lean:27-48`. Each of `DictValue.value`, `Dict.Sat`,
`Dict.WellFormed`, `Dict.extend`, `Dict.WellFormedKeys` is equal by `rfl` to
the term of `plan.md:17-36` with Revision 2 items 1 and 7 (binder types in
`Sat` and `WellFormed`; `WellFormedKeys` as in the plan review). I also read
`Dict.lean:83-109` against the plan: the text is the same.

### 2. Statements

`Statements.lean` has 53 examples: the 5 definitions and 48 statements. Each
statement is copied from `plan.md`, Revision 2 or `plan-review-round1.md`, and
its proof is the library theorem applied to the hypotheses, so a weaker
library statement or an added hypothesis would not typecheck. All typecheck.
None is missing and none is weakened.

| Deliverable | Result |
|---|---|
| Item 1: inversion, the two errors with their messages | as agreed. The first message also checked by evaluation: `pivot 0 1 ∅` is that error, by `rfl` (`:70`) |
| Item 2: lookups on `pivot.updatedRows`, no hypothesis | as agreed. The plan's three sentences for `pivot l e d = .ok d'` follow in one `rw` each (`:84-100`) |
| Item 3: the unconditional value formula; the short form from `hc`, `hl`; the equivalence with `c ≠ 0`; `value_substitute` | as agreed. The equivalence is oriented as the plan writes it |
| Item 4: `pivot_sat_iff` | the statement of `plan.md:72-75` exactly; `pivot_sat_of_sat` without `he` |
| Item 5: `pivot_wellFormed` | from `d.WellFormed` and `pivot l e d = .ok d'` alone |
| "the entering variable is not basic" | `Dict.WellFormed.not_mem_of_getElem?_eq_some`, from `WellFormed`, `hrow`, `hc`, `c ≠ 0` |
| `pivot_sat_iff_of_wellFormed` | from `WellFormed`, `hrow`, `hc`, `c ≠ 0`, `h` alone |
| Items 6 and 7: the `extend` lemmas, the basic solution | as agreed; `extend_of_not_mem` and `extend_eq_self_of_sat` need no `WellFormed` |
| The six coefficient and constant lemmas, `pivot_constant` | as agreed, no hypothesis on the six |
| `WellFormedKeys.wellFormed`, `pivot_wellFormedKeys` | as agreed |
| The five lemmas taken from point 11 | as agreed |

**The counterexamples.** They are the negation of the statement without the
hypothesis. `Statements.lean:262` defines `MainStatement`, the statement of
`pivot_sat_iff` with each of `hc0`, `hl`, `he` behind a switch. With all three
on it is proved by `pivot_sat_iff` (`:271`). With one off it is refuted by the
library's theorems (`:275-295`): twice for `hc0` and for `hl`, once per
direction, and once for `he`. Each library theorem refutes one direction of
the equivalence, which is stronger than refuting the equivalence. Since
`pivot_sat_iff` is a theorem, a witness can only work if the dropped hypothesis
fails in it, and it does: `c = 0` in `rowC`, the coefficient of `x0` in its own
row is 1 in `rowL`, and `x1` is basic in `dictE` (`:299-306`).

The report's deviations 1 to 7 are all as described: changes of form, renames
and additions. Its counts are right (31 named declarations in `Dict.lean`, 63
in `Pivot.lean`).

### 3. No cheating

- Whole-word `grep` for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`,
  and also `admit`, `implemented_by`, `extern`, `opaque`, `csimp`, in `Linear/`
  and `Linear.lean`: no hits.
- The two files contain no `attribute`, `instance`, `macro`, `notation` or
  `local` line. The only non-declaration commands are `set_option
  autoImplicit false`, `open Std`, `universe u` and two `variable` lines.
- `git diff --stat proof/linear-expr...HEAD`: outside `docs/`, the commit adds
  the two files and two import lines to `Linear.lean`. No solver, spec, test or
  library file is touched.
- `#print axioms` for 26 declarations of my choice (the definitions, the main
  theorems, the deepest helpers, all five counterexamples): `propext`,
  `Classical.choice`, `Quot.sound` only.
- My own walk over every constant the two modules add, auxiliary ones
  included: 107 theorems and 14 definitions, none an `axiom`, `opaque` or
  unsafe, none depending on any other axiom.
- `impl-check/Axioms.lean` re-run: output identical to `axioms.out`.
- `lake build`: succeeds. Each of the two files run directly gives no warning.
  No bare `simp` in either.

### 4. Usability for the next step

All in `NextStep.lean`, with `Proofs/Dict.lean`, `Proofs/Pivot.lean` and
`Proofs/LinearExpr.lean`. Solver definitions are unfolded; `Dict.Sat`,
`Dict.WellFormed`, `Dict.extend` and `evalLinear` never are. Everything
compiled on the first attempt, apart from the one place of finding 1.

| Proved | How it went | Line |
|---|---|---|
| The ratio test's result is a row with `c < 0`, a non-negative constant, not the objective's | `minimumBy_mem`, `List.mem_filterMap`, case splits | 62 |
| The ratio test's `none`: no feasible row has a negative coefficient at `e` | `minimumBy_eq_none_iff`, `List.filterMap_eq_nil_iff` | 92 |
| **One step** (`step`): `WellFormed`, the same solutions, feasibility given the ratio-test minimality, the objective row still present with a constant that has not gone down | `pivot_wellFormed` and `pivot_sat_iff_of_wellFormed` are one term each. Feasibility is 9 lines | 122 |
| **The loop** (`simplexPivot_sat_iff`): by induction on fuel, the real `simplexPivot` returns a well-formed dictionary with the same solutions | 20 lines; only `WellFormed` is carried, as the plan review predicted | 162 |
| **Optimality** (`objective_le_constant`, `basicSolution`, `optimal`): no positive objective coefficient gives `x z ≤ d.extend (fun _ => 0) z` for every solution non-negative off `z`; the basic solution is one | works; finding 1 | 192, 212, 228 |
| **Unboundedness** (`ray`, `unbounded`): every point of the ray is a solution, non-negative off `z`, with objective `zrow.constant + coeff zrow.varMapSum e * t` | `Dict.sat_extend` and `Dict.extend_single_of_getElem?_eq_some`; 12 lines | 241, 263 |

What I noticed, none of it a defect of this branch:

- **Three things fit well.** `rw [pivot_eq_ok hrow hc] at h` goes straight
  through the `do` block of `simplexPivot` (`:180`). "The entering variable is
  not the objective variable" is `hwf.not_mem_of_getElem?_eq_some` plus
  `mem_of_getElem?_eq_some` (`:138-139`). `WellFormed.coeff_self` is what makes
  the optimality bound indifferent to the sign of the objective variable.
- **Feasibility goes backwards, and `pivot_constant` goes forwards.**
  Feasibility of the new dictionary starts from a row of the *new* dictionary.
  `pivot_constant` starts from a row of the old one, so it does not apply; it
  does apply to the objective row (`:152`). The backward route is two rewrites,
  `eq_updatedRows_of_pivot_eq_ok` then `getElem?_updatedRows_eq_some_iff`,
  followed by `substitute_constant` and `pivotEnteringRow_constant` (`:143-150`).
  That is short enough that I would not add a lemma.
- **For the next plan, not this branch: `≤` and division on `Rat`.** The ratio
  test compares `constant / (-coeff)` (`TwoPhase.lean:110`). Core has the
  strict `Rat.lt_div_iff` and `Rat.div_lt_iff`, no `≤` form and no
  `div_nonneg`. I proved what the step needs locally (`NextStep.lean:29-42`;
  the two general ones again at `Proposals.lean:61`, `:64`):

  ```lean
  theorem le_div_iff_mul_le {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b
  theorem div_nonneg_of_pos {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b
  ```

  I took the ratio-test minimality as a hypothesis, as the brief says, so the
  order used by `minimumBy` there is untested.

### 5. Quality

- **Organisation.** Good. `Dict.lean` does not depend on `pivot`. `Pivot.lean`
  goes inversion, lookups, helpers, values, solutions, well-formedness,
  counterexamples, and after the inversion no proof mentions `pivot` itself.
  `getElem?_updatedRows_eq_some_iff` and the simpler `sat_updatedRows_iff` are
  real improvements on my scratch proofs: the two directions of the main
  theorem are 3 and 10 lines.
- **Docs.** Every definition and theorem has a doc comment that says what it
  is for. I checked the claims in them that are not statements of the theorem
  below (what happens when `l = e` or `e` is basic, `x0 = x0 + 1` has no
  solution, only one direction of `mem_substitute` holds, the converse of
  `WellFormedKeys.wellFormed` fails): all true.
- **Names.** `Std` style, consistent with the lemma library. One remark, no
  change asked: the `*_substitute*` lemmas are about `pivot.substitute`, and
  the solver has a second `substitute`
  (`optimizeFeasibleSystem.phase2ObjectiveRow.substitute`, `TwoPhase.lean:416`).
  The names were mine, from the plan review. The phase-two branch should name
  its lemmas after `phase2ObjectiveRow` to keep the two apart.
- **`simp` attributes.** None, and that is right (finding 4 is about the
  stated reason only). I needed none in `NextStep.lean`.
- **Robustness.** `rw`, `simp only` with explicit lists, and named `Rat`
  lemmas; `grind` 10 times, each on a `Rat` identity that is already exposed.
  The seven `rename_i` after `split` depend on the order `split` introduces
  hypotheses in, as in the lemma library. Each file compiles in about a second.

---

## Findings

### 1. should-fix: no lemma about the sign of a row's value

**Location.** `Dict.lean:132-174`, section `DictValue.value`.

**Evidence.** `Dict.lean:134-136` says "A later proof should use these rather
than unfold `DictValue.value`". The optimality bound cannot: after
`rw [hx z zrow hz]` the goal is `zrow.value x ≤ zrow.constant`, and the section
has equalities only. I had to `unfold DictValue.value` and apply
`evalLinear_nonpos` (`NextStep.lean:198-208`). It is the one place in
`NextStep.lean` where a definition of this branch is opened.

**Change.** Add to the section, after `DictValue.value_single` (proofs at
`Proposals.lean:27`, `:35`; the bound with the first of them, `value` left
folded, at `:42`):

```lean
/-- A row's value is at most its constant when every term of the row is
non-positive. With "no positive objective coefficient" this is the optimality
bound. -/
theorem DictValue.value_le_constant (row : DictValue) (x : Assignment)
    (h : ∀ v, coeff row.varMapSum v * x v ≤ 0) : row.value x ≤ row.constant

/-- A row's value is at least its constant when every term of the row is
non-negative. -/
theorem DictValue.constant_le_value (row : DictValue) (x : Assignment)
    (h : ∀ v, 0 ≤ coeff row.varMapSum v * x v) : row.constant ≤ row.value x
```

I have a consumer for the first only. The second is its mirror, as
`evalLinear_nonneg` is of `evalLinear_nonpos`; take it or leave it.

### 2. nit: the two lookup lemmas belong in `MapLemmas.lean`, for any map

**Location.** `Dict.lean:120-130` (`mem_of_getElem?_eq_some`,
`not_mem_of_getElem?_eq_none`).

**Evidence.** The report asks for this decision. The two lemmas say nothing
about dictionaries. They are stated for `TreeMap Var β` only, while the
lookup lemmas of `MapLemmas.lean` are stated for any `α β cmp`. `Std` has
neither direction (I checked `Std/Data/TreeMap/Lemmas.lean`: it has
`mem_iff_isSome_getElem?`, `getElem?_eq_some_iff` and `getElem?_eq_none`).
They are used throughout the two new files, and the library proves the first
inline at `LinearExpr.lean:865`.

**Change.** Move both to `MapLemmas.lean`, generalised (proofs at
`Proposals.lean:100`, `:104`), and use the first at `LinearExpr.lean:865`:

```lean
theorem mem_of_getElem?_eq_some {m : TreeMap α β cmp} {k : α} {b : β} (h : m[k]? = some b) : k ∈ m
theorem not_mem_of_getElem?_eq_none {m : TreeMap α β cmp} {k : α} (h : m[k]? = none) : k ∉ m
```

with `[TransCmp cmp]`. The call sites do not change.

### 3. nit: explicit arguments that a hypothesis determines

**Location.** `Pivot.lean:390` (`value_pivotEnteringRow_of_coeff_eq_zero`),
`:399` (`value_pivotEnteringRow_iff`), `:431` (`value_substitute_of_eq`),
`:333` (`mem_substitute`).

**Evidence.** Both files state the convention "an argument that a hypothesis
determines is implicit" (`Dict.lean:67-68`, `Pivot.lean:61-62`), and the
report lists four lemmas changed to follow it. These four do not: the
library's own uses read `value_pivotEnteringRow_iff l e row c x hc hc0 hl`
(`Pivot.lean:471`, `:488`), where `hc` and `hl` fix `l`, `e`, `row` and `c`.
My scratch file had them explicit, so this is inherited from it.

**Change.** Make implicit: `l e row c` in the first two; `e p x` in
`value_substitute_of_eq`; `e p r v` in `mem_substitute`. The statements do not
change.

### 4. nit: the reason given for "no `@[simp]`" does not apply to `Pivot.lean`

**Location.** `Pivot.lean:61` ("As in `Proofs/Dict.lean`: no lemma here is
`@[simp]`"), referring to `Dict.lean:65-66` ("each either has a hypothesis or
rewrites an assignment").

**Evidence.** In `Pivot.lean` the lookups and the helper lemmas have no
hypothesis and rewrite no assignment (`getElem?_updatedRows`,
`mem_updatedRows`, `coeff_pivotEnteringRow`, `coeff_substitute`,
`substitute_constant`, and others). By the lemma library's rule they would be
`simp` lemmas. Leaving them out is still the right call, for a reason the file
does not give: with `getElem?_updatedRows` and `mem_updatedRows` both `simp`,
a lookup at a variable `simp` can prove basic is rewritten by core's
`getElem?_pos` first and stops at
`(pivot.updatedRows l e d p)[v] = pivot.substitute e p d[v]`
(`Proposals.lean:81`). This is what the lemma library's review found for
`withoutKeys`.

**Change.** In `Pivot.lean:61` read: "No lemma here is `@[simp]`. The lookups
and the helper lemmas have no hypothesis, but they are used by name: as `simp`
lemmas, a lookup next to `mem_updatedRows` is rewritten by core's
`getElem?_pos` first and gets stuck."
