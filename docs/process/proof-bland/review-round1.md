Reviewed commit: fd728b2

# Implementation review, round 1: termination of `simplexPivot` (branch `proof/bland`)

**Verdict: approve.**

The theorem in the library is the agreed one, it is proved on the three
standard axioms, and the conversion from the scratch is faithful at the level
of the kernel, not only of the text. Nothing outside the two new files, the
four named lemmas and two import lines was touched. `solve_correct :
Correct solve` and the total solver's theorems follow from the library alone.

I have seven findings. All are in comments: three low, three nits, one
optional. None touches a statement, a definition or a proof, so none needs a
re-review. They can be applied here or in the final branch, which rewrites
documentation anyway.

The plan for the final branch gets its own section and its own verdict at the
end: **changes needed**, one wrong number and four additions.

## What was checked

Every check below was run against a clean build of an exported copy of
fd728b2 (`git archive`), unless the row says otherwise.

| Brief | Check | Result |
| --- | --- | --- |
| 1 | Agreed statement of `simplexPivot_terminates`, as a `∀` with nothing opened (`Walk.lean`) | accepted by Lean |
| 1 | Kernel closure of `simplexPivot_terminates` | 6,569 constants; axioms `Classical.choice`, `Quot.sound`, `propext` and no other; no `opaque` of the library; nothing unsafe or partial |
| 1 | Kernel closure of `simplexPivot_terminates_of_varsBelow` | 6,566 constants; the same |
| 1 | Audit of the 50 added declarations: instance, `simp`, reducibility, `implemented_by`, `extern`, protected, private | none has any |
| 1 | Whole-word scan of the 1,153 added lines for `sorry`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `instance`, `notation`, `macro`, `syntax`, `attribute`, `local`, `scoped`, bare `simp`, `unfold`, and for `@[` | hits in prose only |
| 2 | Text: 44 statements, 6 definitions, the `variable` lines in force, by script against `scratch/Bland.lean` | 44 of 44 and 6 of 6 identical |
| 2 | Text: the 44 proofs | 43 identical; `not_mul_pos_of_pos_of_neg` differs, as Revision 2 item 6 asks |
| 2 | Kernel: type of each of the 50 declarations, value of each definition and of its 3 auxiliaries, scratch compiled on d9a5086 against the library on fd728b2 | the two dumps are byte-identical (6,304 lines) |
| 2 | Marks of Revision 2 item 3; `basisCode` comment of item 2 | as specified |
| 3 | `git diff proof/sound fd728b2` outside `docs/` | 5 files, 1,153 lines added, 0 removed |
| 3 | Spec files, `Types.lean`, `Util.lean`, `Solver/`, `Test/`, `Proofs/Termination.lean`, `Proofs/Sound.lean`, build files | unchanged |
| 3 | Kernel inventory of every constant of `Linear.*`, base against head | 1,804 to 1,891; none removed, none changed; 87 added: the 50 and 37 generated auxiliaries |
| 3 | Clean build of fd728b2: `lake build`, `lake build Test` | 62 jobs and 18 jobs, success, no warning |
| 3 | Clean build of the first commit, 2ac8db2 | 58 jobs and 18 jobs, success, no warning |
| 3 | Evaluation against the library, fuel `2 ^ N` | 947,968 runs, all answered, no basis twice |
| 4 | `impl-check/Compose.lean` | exit 0, no output |
| 4 | `impl-check/Axioms.lean` | reproduces `axioms.out` exactly |
| 4 | `solve_correct`, `twoPhaseSimplexTotal` and its theorems from the library alone (`Total.lean`) | compile; three standard axioms each |

### 1. The theorem

- **The statement rests on** `simplexPivot` and its helpers
  (`Solver/TwoPhase.lean`, with `minimumBy` and `combineVarLitMapSums` of
  `Util.lean`), `Dict.Feasible`, `Dict.WellFormed`, `coeff` and the types,
  followed through definitions. No definition of this branch is among them.
  `simplexPivot_terminates_of_varsBelow` adds `Dict.VarsBelow`.
- **Nothing is unused.** All 46 named declarations of the two new files are
  in the closure of `simplexPivot_terminates`.
- **The closure walk covers the library too**: the three axioms are the only
  axioms among all 6,569 constants, not only among the new ones. A
  `native_decide` would show as an axiom named after its theorem, a `sorry`
  as `sorryAx`.

### 2. Faithful conversion

The report's claim holds, and more strongly than it states.

- **Text** (`compare_text.py`, reading the files with `git show fd728b2`).
  The two new files declare 30 and 16 things, all the scratch's. Their only
  other commands are `namespace`, `set_option autoImplicit false` and
  `open Std`. The two shared files gained exactly the four lemmas.
- **Kernel** (`make_dump.py`). `DumpScratch.lean` is the scratch, verbatim
  after its import line, compiled where it still compiles (worktree
  `lean-sound`, d9a5086). `DumpLibrary.lean` reads the library at fd728b2.
  Each prints the full term of every type and of every definition's value.
  The outputs are identical: SHA-256 `c166e23aae16ade2…` for both. One thing
  is normalised: the generated name of a binder the user did not write, which
  contains the file name and which the kernel ignores.
- **Marks.** `Dict.direction`, `basisCode`, `seqCons`: "For the proofs of
  this file only." `PivotStep`, `IsRun`: "For the proofs of
  `Proofs/Bland.lean` and `Proofs/SimplexPivotTermination.lean` only." Both
  module docs say no main theorem mentions them. `Dict.VarsBelow` is under
  "The definitions a reader has to trust". `basisCode` has the corrected
  comment.
- I agree with the implementor's deviation 2: in `Bland.lean` the two quoted
  results are called steps of the proof, and "main theorem" means the two of
  `SimplexPivotTermination.lean`. That keeps the marks true.

### 3. No cheating

- **The inventory is the strong form of "nothing else changed".** Two of the
  four lemmas were inserted in the middle of shared files, so everything
  after them is compiled in a larger environment. `Inventory.lean` hashes the
  type of every constant of `Linear.*`, and the value of every definition, on
  d9a5086 and on fd728b2. No existing statement or definition changed.
- **Two commits, not the plan's four.** 2ac8db2 has the four lemmas and
  fd728b2 the rest. Each builds from a clean export. `impl-stages/` keeps the
  intermediate states.
- **Evaluation** (`AdversarialLibrary.lean`,
  `adversarial-library-results.txt`). The file now proves
  `answers_of_tests`: a dictionary that passes the three Boolean tests
  satisfies the hypotheses of the library's
  `simplexPivot_terminates_of_varsBelow`. So each run is an instance of the
  theorem, with the theorem's own fuel `2 ^ N`.

  | Family | Runs | Most pivots | Out of fuel | "Impossible" | Basis twice |
  | --- | --- | --- | --- | --- | --- |
  | `hand`, all 14 | 14 | 7 | 0 | 0 | 0 |
  | `small`, `z` = 0 and 3, every dictionary | 393,660 | 3 | 0 | 0 | 0 |
  | `wide`, layouts 1 and 7, every third dictionary | 354,294 | 5 | 0 | 0 | 0 |
  | `random`, two new seeds | 200,000 | 10 | 0 | 0 | 0 |

  188,873 of the random dictionaries have a basic variable as a zero key of
  some row.

### 4. Composition

`Total.lean` is `import Linear` followed by the tail of my plan review,
unchanged. Nothing of the termination proof is in it any more.

| Declaration | Axioms |
| --- | --- |
| `solve_terminates : Terminates solve` | `propext`, `Classical.choice`, `Quot.sound` |
| `solve_correct : Correct solve` | the same |
| `twoPhaseSimplexTotal` (the definition) | the same |
| `twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver` | the same |
| `twoPhaseSimplexTotal_agrees` | the same |
| `exists_fuel_twoPhaseSimplex_eq_ok` | the same |

- The closure of `solve_correct` is 8,444 constants and that of
  `twoPhaseSimplexTotal_sound` 8,475; no axiom but the three, no `opaque`,
  nothing unsafe.
- The statement of `solve_correct` has two constants, `Correct` and `solve`.
- The total solver runs: the three small problems of the plan review give
  the same answers as before.

### 5. Readability

I read both module docs against the proofs, sentence by sentence. The five
steps of "The argument" in `Bland.lean` are true of `IsRun.basis_ne` and can
be followed without reading Lean. The two steps the plan left implicit, why
`s ≠ t` and why the product at `t` is negative, are spelled out correctly.
"Three points about this solver" is accurate. The counting and fuel
paragraphs of `SimplexPivotTermination.lean` are accurate. What I would
change is in findings 3 to 7.

## Findings

### 1. Low: an evaluation figure in a doc comment

`Proofs/SimplexPivotTermination.lean`, lines 345 to 347, doc comment of
`simplexPivot_terminates_of_varsBelow`: "In the evaluation made for the review
of this proof, 6.96 million feasible dictionaries run with fuel `2 ^ N + 1`,
the longest run made 13 pivots."

- It is the only sentence in `Linear/` that cites something outside the
  library, and it gives no path. A reader cannot check it.
- It is not the longest run on record. The planner's
  `scratch/sanity-results.txt` (line 157) has one of 16 pivots. The
  implementor's report says the same (deviation 3).
- The figure was mine. In the plan review I gave it as evidence that the
  comment should carry the caveat, and Revision 2 item 3 carried the figure
  along.

**Change:** delete that sentence. The paragraph then reads: "`2 ^ N` is a
bound for the proof, not a cost: it counts every set of variables below `N`
as a possible basis."

### 2. Low: the contents list of `MapLemmas.lean` has no entry for the new section

The header of `Proofs/MapLemmas.lean` says "Contents, one section per
stand-in" and lists every section, including "Order and division on `Rat`"
(lines 30 to 32). The new section "Signs of a product on `Rat`" is not
listed. The plan left the contents lists to the orchestrator; at fd728b2 the
entry is missing.

**Change:** insert after line 32:

```
* Signs of a product on `Rat`: a positive number times a negative one is not
  positive, and a positive product whose first factor is not positive has two
  negative factors. Not about a stand-in; the termination proof reads the
  sign of a product of two coefficients, and `grind` does not decide it.
```

The contents list of `LinearExpr.lean` already covers its two additions.

### 3. Low: the identity's formula in the module doc holds for a non-basic `e` only

`Proofs/Bland.lean`, lines 150 to 152: "In the usual notation, with `B` the
basis of `d₁` and `a_ie` the coefficient of `e` in the row of `i` in `d₁`:
`c_e = c*_e + Σ_{i ∈ B} c*_i a_ie`."

The theorem is stated for every `e`. For `e` basic in `d₁` the direction at
`e` is `a_ee`, not 1, so the term `c*_e` is not there, and the formula as
written is false when `c*_e ≠ 0`. The doc comment of the theorem (line 270)
has the caveat; the module doc dropped it.

**Change:** replace "`c_e = c*_e + Σ_{i ∈ B} c*_i a_ie`. The proof" with

```
`c_e = c*_e + Σ_{i ∈ B} c*_i a_ie` for `e` not basic in `d₁`, which is the
case the argument uses (for a basic `e` the theorem holds without the term
`c*_e`). The proof
```

### 4. Nit: "never uses which variable was chosen"

`Proofs/Bland.lean`, lines 9 to 11: "`Proofs/SimplexPivot.lean` proves that
the answers of the loop are true and never uses which variable was chosen."

Read literally this is false: those proofs use that the entering variable has
a positive coefficient and that the leaving row has the least ratio. What
they never use is that the least variable is taken.

**Change:** "… proves that the answers of the loop are true and never uses
that the least variable was chosen, in either selection."

### 5. Nit: the letter `t` means two things in one module doc

In "The argument" of `Proofs/Bland.lean`, `t` is the largest entering
variable. In "How the proofs are organised", items 1 and 2, `t` is the
parameter of a ray and the length of a step ("constant `t ≥ 0`", "then
`t = 0`"). A reader who has just followed the five steps meets "`t = 0`"
about something else.

**Change:** append to the sentence at lines 142 to 143 ("Throughout, `e` is
the entering variable …"):

```
In items 1 and 2, `t` is a number, the parameter of a ray or the length of a
step, as in `Proofs/Dict.lean`; it is not the variable `t` of the argument
above.
```

### 6. Nit: "no proof mentions" is true of the file, not of the proof

`Proofs/Bland.lean`, line 304, section doc: "after them no proof mentions
`simplexPivot.ratioTest`, `minKey?` or `pivot`."

True of the rest of `Bland.lean` (lines 447 to 721 mention none). Not true of
the termination proof as a whole: `pivot_varsBelow`, `pivot_ne_outOfFuel` and
`exists_isRun_of_outOfFuel` in the other file mention them. The module doc
(line 168) already says "no proof of this file".

**Change:** "after them no proof of this file mentions".

### 7. Optional: name the three older definitions the statements rest on

`Proofs/SimplexPivotTermination.lean`, "The definitions a reader has to
trust" (lines 36 to 44), lists `Dict.VarsBelow` only. Both theorems are also
stated with `Dict.Feasible`, which is written with `Dict.WellFormed` and
`coeff` (`Walk.out`). `Proofs/Termination.lean` names the three since the
soundness review; this file could say the same.

**Change:** add after line 44:

```
Both theorems are also stated with `Dict.Feasible` (`Proofs/Feasible.lean`),
which is written with `Dict.WellFormed` (`Proofs/Dict.lean`) and `coeff`
(`Proofs/LinearExpr.lean`). A reader of either theorem has to read those
three; they are not definitions of this file.
```

## Review of the final-branch plan

`_orchestration/next-plans/proof-total-plan.md`.

**Verdict: changes needed.** One number is wrong and four things are missing.
The design is right, and nothing in it needs a second look once these are in.

What I confirm:

- **Nothing is left to prove.** Every statement of deliverables 1 and 2
  compiles against fd728b2 itself (`Total.lean`, clean export), on the three
  standard axioms.
- **Placement.** `solve_terminates` and `solve_correct` in
  `Proofs/Termination.lean`, the function in a new `Solver/Total.lean`. The
  new import creates no cycle: `SimplexPivotTermination.lean` imports
  `Bland.lean` only.
- **The tests can be written as planned.** `Test/Support.lean` derives `BEq`
  for `SimplexResult`, and the Bland cycling LP is the guard `bland-1`.
- **The sanity-file sentence** of deliverable 3 is the right edit.

### P1. Wrong: "329 recorded cases"

`Test/TwoPhase.lean` has 327 `#guard`s. Counting the string `#guard` gives
329 because the header comment contains it twice. `Test/Util.lean` has 77
more, and its header says every expected value is the output of the Haskell
library. `docs/process/port-two-phase/report.md` also records "301 blocks,
327 guards".

**Change** in deliverable 6: "404 recorded cases (327 in
`Test/TwoPhase.lean`, 77 in `Test/Util.lean`)".

### P2. Missing: two sentences of `Proofs/SimplexPivot.lean` are now inaccurate

The implementor found this (report, "Imprecise, found while reading"); I
checked it. The file says the last conjunct of `simplexPivot_step` is there
for the termination proof. The termination proof drops it (`Bland.lean` lines
385 and 394) and takes the growth of the constant from `pivot_constant` (line
412). The only use of that conjunct anywhere is the row it provides to
`simplexPivot_error` (`SimplexPivot.lean` line 467). The plan limits edits to
named files and does not name this one.

**Change:** add `Proofs/SimplexPivot.lean` to deliverable 1, comments only:

- Lines 71 to 74, replace "Two facts are stated … (the last conjunct of
  `simplexPivot_step`)." with:

  ```
  One fact is stated for the termination proof all the same, because it comes
  out of the proofs here: the tie-break of the ratio test (the last conjunct
  of `ratioTest_eq_some`), which `Proofs/Bland.lean` uses. The last conjunct
  of `simplexPivot_step` says that the objective constant does not decrease.
  The termination proof does not use it: it needs by how much the constant
  grows, and takes that from `pivot_constant` (`PivotStep.constants`).
  ```

- Lines 324 to 325, replace "The loop theorems use the first three. The
  fourth is for the termination proof." with:

  ```
  The loop theorems and the termination proof use the first three, and
  `simplexPivot_error` uses the row of the fourth. That the constant did not
  decrease is used by no later proof.
  ```

### P3. Missing: the comment findings above, if they are not applied on `proof/bland`

Findings 1 to 7 edit comments of `Proofs/SimplexPivotTermination.lean`,
`Proofs/MapLemmas.lean` and `Proofs/Bland.lean`. If they wait for the final
branch, name those three files in deliverable 1, comments only.

Two small things belong to the same rewrite of `Proofs/Termination.lean`: the
code block under "What is proved" gains the two new statements, and the last
paragraph of "What is not proved" (the three definitions a reader of the
conditional theorems has to read) stays, since it is still true of them.

### P4. Missing in the README: what running the code trusts, and what is not proved

The list of what a reader must trust is right for the theorems. Two things
would make it exact:

- **Running is not covered.** The theorems are about the definitions as
  Lean's kernel reads them. A compiled run also trusts Lean's compiler and
  runtime, which nothing here verifies.
- **A "not proved" list**, in the README's own words: no bound on running
  time (the only bound proved is `2 ^ N` pivots for one run of the loop);
  which optimal point is reported when there are several; anything about
  `feasibleSystem` beyond `none` or `some`; agreement with the Haskell, which
  is tested. The first three are what `Sound` and `Correct` themselves
  disclaim.

And take the usage example verbatim from a `#guard` of `Test/Total.lean`, so
that the build checks what the README shows.

### P5. Verification: three additions

- Add `solve_terminates` and the definition `twoPhaseSimplexTotal` to the
  `#print axioms` list.
- Back "No statement or proof in either file changes" at the kernel level.
  `docs/process/proof-bland/impl-review-scratch/Inventory.lean` does it: run
  it on fd728b2 and on the new head and compare. Expected: none removed, none
  changed; added `solve_terminates` and `solve_correct`, the definition and
  its three theorems, and generated auxiliaries.
- The unchanged-files check should also name `Types.lean`, `Util.lean`,
  `Solver/TwoPhase.lean`, `Test/TwoPhase.lean`, `Test/Util.lean` and
  `Test/Support.lean`, and show that the diff of `SpecTerminationSanity.lean`
  is the one sentence.

### P6. Optional: define the total solver from the two facts the search needs

```lean
def twoPhaseSimplexTotal : TotalSolver :=
  SpecTerminationSanity.totalByDoubling solve solve_terminates solve_fuelMonotone
```

The plan's text projects both facts out of `solve_correct`, so the
definition a user reads appears to depend on the soundness proof. It does
not: the search needs termination and monotonicity only. With this form
`twoPhaseSimplexTotal_sound` is still `sound_totalByDoubling solve_correct`,
by proof irrelevance (`TotalAlt.lean` compiles on fd728b2, same axioms). If
taken, change the text the plan fixes "exactly as given".

## What I ran and wrote

- No git write. No tracked file edited.
- **Written in `docs/process/proof-bland/impl-review-scratch/`:**

  | File | What it is |
  | --- | --- |
  | `compare_text.py`, `compare_text.out` | the text comparison with the scratch |
  | `make_dump.py`, `Dump.lean.in`, `DumpScratch.lean`, `DumpLibrary.lean`, `dump-compare.out` | the kernel comparison of the 50 declarations |
  | `Inventory.lean`, `inventory-diff.out` | every constant of `Linear.*`, base against head |
  | `Walk.lean`, `Walk.out` | statements, closures, audit |
  | `Total.lean`, `Total.out`, `TotalAlt.lean` | the composition, and the alternative of P6 |
  | `AdversarialLibrary.lean`, `adversarial-library-results.txt` | the evaluation against the library |
  | `clean-build-head.log`, `clean-build-commit1.log` | the two clean builds |

- **Outside the repository:** the exported copies of fd728b2 and 2ac8db2 and
  their builds, in the session's scratch directory.
- **In `lean-sound`** (d9a5086, clean): `lake env lean` on `DumpScratch.lean`
  and `Inventory.lean`, which reads its build output and writes nothing.
- **A correction to my plan review's method.** There I reported "exit 0" for
  the two composition files from a command that piped Lean's output through
  a filter, so the status I read was the filter's. I re-ran both without the
  pipe: Lean exits 0 on each (`SolveCorrect.lean` on d0c1c82,
  `SolveCorrectOnSoundLibrary.lean` on d9a5086). Every exit status in this
  review was read from Lean directly.
- **To repeat**, in a tree at fd728b2 that has been built:

      python3 docs/process/proof-bland/impl-review-scratch/compare_text.py fd728b2
      python3 docs/process/proof-bland/impl-review-scratch/make_dump.py
      nix develop -c lake env lean docs/process/proof-bland/impl-review-scratch/DumpLibrary.lean   # and DumpScratch.lean in a tree at d9a5086; compare the outputs
      nix develop -c lake env lean docs/process/proof-bland/impl-review-scratch/Inventory.lean     # in both trees; compare the outputs
      nix develop -c lake env lean docs/process/proof-bland/impl-review-scratch/Walk.lean
      nix develop -c lake env lean docs/process/proof-bland/impl-review-scratch/Total.lean
      nix develop -c lake env lean --run docs/process/proof-bland/impl-review-scratch/AdversarialLibrary.lean hand

- **Not done.** I did not build the intermediate stages under `impl-stages/`
  (the two commits that exist were built). The evaluation is a sample of the
  plan review's families, as the brief allows, not all of them.
