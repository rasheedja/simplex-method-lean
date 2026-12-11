# Plan review, round 1: termination of `simplexPivot` (Bland's rule)

**Verdict: changes needed.** All of them are to the text of the plan: one
wrong doc comment, how three definitions are marked, the base, two sentences
of other files that become false, and two lines of verification (points 4 to
7). No statement, no definition body and no proof needs to change. If the
points are taken as written I do not need a second round.

What matters most:

- **The theorem is the one wanted and it is proved.** Points 1 to 3.
- **`theorem solve_correct : Correct solve` compiles with no hypothesis**, on
  the standard axioms only, in two ways: against the soundness scratch on the
  merged library (d0c1c82), and against the soundness library as committed
  while I worked (`proof/sound`, d9a5086). Point 2.
- **I could not break it by evaluation**: 6,963,963 runs with fuel
  `2 ^ N + 1`, none out of fuel, none "impossible", no basis visited twice.
  Point 3.

Points 1 to 3 are confirmations with their evidence. Points 4 to 7 are the
changes. Point 8 is optional. Then the planner's three questions, the final
branch, and what I ran and wrote.

## Confirmations

### 1. The theorem is the one wanted

- **Kernel check.** `nix develop -c lake build` in this worktree (97e9b3a):
  36 jobs, success. `lake env lean docs/process/proof-bland/scratch/Bland.lean`
  prints the four axiom lines and nothing else. The copy reviewed has 820
  lines, SHA-256 beginning `3c1f672834e956a8` (the same copy the soundness
  implementation review composed with).
- **The statement.** Its constants, each with the module it comes from
  (`#review_type` in `review-scratch/SolveCorrect.out`): `simplexPivot` from
  `Linear.Simplex.Solver.TwoPhase`; `Dict.Feasible` from
  `Linear.Simplex.Proofs.Feasible`; `Dict`, `DictValue`, `Var`, `SolverError`
  from `Linear.Simplex.Types`; `Std.TreeMap.instMembership` and `instOrdNat`
  for `z ∈ d`; the rest is core (`Eq`, `Exists`, `Except.ok`, `Option`,
  `Nat`). No constant of the scratch file is in it, so none of the six new
  definitions is. The only hypotheses are `hf` and `hz`.
- **The dependency path.** The closure of `simplexPivot_terminates` over
  types and values is 6,576 constants. Axioms in it: `Classical.choice`,
  `Quot.sound`, `propext`, and no other. This toolchain records a
  `native_decide` as an axiom named after its theorem and a `sorry` as
  `sorryAx`; I tested both, and neither kind is in the closure. No `opaque`
  declared in the file, no `unsafe` or `partial` constant.
- **Nothing is unused.** The closure holds 50 constants of the scratch file:
  all 6 definitions and all 44 theorems.
- **The text.** A whole-word search of `Bland.lean` for `sorry`, `axiom`,
  `opaque`, `native_decide`, `unsafe`, `partial`, `instance`, `notation`,
  `macro`, `syntax`, `attribute`, `implemented_by`, `extern`, `local`,
  `scoped`, `private`, `noncomputable`, `unfold`, bare `simp`, and for `@[`,
  finds two hits, both in prose. The only `set_option` is
  `autoImplicit false`; the only `open` is `Std`.
- **Shadowing.** No declaration of the file is an instance. None has a
  namesake, once `Linear.Simplex` is dropped, in the root namespace or under
  `Std`, `Linear`, `Std.TreeMap`, `Nat`, `List`, `Rat` or the two sanity
  namespaces (`#review_shadowing`). No top-level name of the file exists in
  the library at d9a5086.

### 2. The hypothesis-free composition compiles

`review-scratch/make_solve_correct.py` writes two files. Each is the
planner's `Bland.lean` unchanged apart from its import line, followed by
`review-scratch/Tail.lean.in`.

| File | Before `Bland.lean` | Compiled in | Result |
| --- | --- | --- | --- |
| `lean-sound/docs/process/proof-sound/review-scratch/SolveCorrect.lean` | `import Linear`, then the soundness scratch `Revision2.lean` | `lean-phase-one`, d0c1c82 | exit 0, no warning |
| `review-scratch/SolveCorrectOnSoundLibrary.lean` | `import Linear` | `lean-sound`, d9a5086, clean tree | exit 0, no warning |

The second is the stronger: there `solve_correct_of_simplexPivot` is the
library theorem of `Proofs/Termination.lean`. Both contain

```lean
theorem solve_correct : Correct solve :=
  solve_correct_of_simplexPivot simplexPivot_terminates
```

- `#print axioms solve_correct`: `[propext, Classical.choice, Quot.sound]`.
- Its closure: 8,450 constants on d0c1c82 and 8,445 on d9a5086, the same
  three axioms, no local `opaque`, nothing unsafe.
- Its statement has two constants, `Correct` (`SpecTermination.lean`) and
  `solve` (`Solver/TwoPhase.lean`).

The soundness implementation review made the same composition on its own
(`lean-sound/docs/process/proof-sound/impl-review-scratch/Correct.lean`) and
got the same answer.

`SolveCorrect.lean` is for a tree without `proof/sound`. In a tree that has
it, its copy of the soundness scratch clashes with the library; use the
second file there.

### 3. The argument, as mathematics

I read all of `Bland.lean` against items 1 to 5 of the plan. Each step's
stated reason is the reason the Lean uses.

- **No lemma hides a hypothesis.** `Dict.coeff_eq_evalLinear_direction` asks
  `WellFormed` of the first dictionary only, and one direction of "same
  solutions". `IsRun.basis_ne` asks `Feasible` of `D 0` and `0 < n`.
  `pivot_varsBelow` asks nothing of a pivot beyond that it succeeds, and
  `exists_isRun_of_outOfFuel` asks nothing of the dictionary. Every
  hypothesis on the path is discharged in `simplexPivot_terminates` from `hf`
  and `hz`.
- **`PivotStep` cannot be the wrong relation.** It is not in the final
  statement, and `exists_isRun_of_outOfFuel` derives it from the solver's own
  equations in `Proofs/Fuel.lean`.
- **The position of `z` is never used.** `z` is compared for equality only
  (`l ≠ z` from the ratio test, `r ≠ z` once). The order comparisons of
  `IsRun.basis_ne` are among `E p`, `E q`, `r` and `L p`.
- **Zero coefficients.** A key with coefficient 0 can only raise `N`. Only
  the counting step reads the keys of rows (`Dict.VarsBelow`,
  `Dict.exists_varsBelow`, `pivot_varsBelow`); everything else reads
  `coeff`. A basic variable may be a key of a row with coefficient 0
  (`WellFormed` allows it, `WellFormedKeys` does not); the proof never asks
  for `WellFormedKeys`.
- **The bound.** `IsRun.length_lt` gives `n < 2 ^ N` for a run of `n`
  pivots. A run out of fuel with fuel `2 ^ N` made `2 ^ N` pivots. So fuel
  `2 ^ N` answers, for every `N` with `d.VarsBelow N`, with no other
  condition on the dictionary.

**Evaluation** (`review-scratch/Adversarial.lean`, results in
`review-scratch/adversarial-results.txt`). Each dictionary is run with fuel
`2 ^ N + 1`, `N` the least bound. A dictionary is run only if it passes
`feasibleB`, and the file proves `feasibleB z d = true → d.Feasible z`, so a
failing run would contradict the statement itself.

| Family | Runs | Most pivots | Out of fuel | "Impossible" | Basis twice | Differs from `simplexPivot` |
| --- | --- | --- | --- | --- | --- | --- |
| `hand`: 14 dictionaries, one per awkward feature | 14 | 7 | 0 | 0 | 0 | 0 |
| `small`: ids 0 to 5, every position of `z`, every choice of two other basic variables, all `3 ^ 9` dictionaries with entries -1, absent, 1 and constants 0 | 1,180,980 | 3 | 0 | 0 | 0 | 0 |
| `wide`: ids 0 to 6, four non-basic variables, nine layouts (`z` = 0, 3, 6), all `3 ^ 12` dictionaries each | 4,782,969 | 5 | 0 | 0 | 0 | 0 |
| `random`: 2 to 4 rows, 3 to 6 columns, random ids with gaps, ties, constants of both kinds, the row of `z` with a constant of either sign | 1,000,000 | 13 | 0 | 0 | 0 | 0 |

- No generated dictionary was infeasible, so none was skipped. No run made
  `2 ^ N` pivots or more.
- In `small` and `wide` every pivot is degenerate.
- 944,386 of the random dictionaries have a basic variable as a zero key of
  some row. The planner's sanity run did not cover that case.
- `hand` includes: a dictionary with only the row of `z`; `z` as a zero key
  of its own row; Chvátal's example with `z` smallest, largest and in the
  middle; the same with every basic variable a zero key of every row; a
  non-basic id 60, so fuel `2 ^ 61 + 1`, answered after 5 pivots; three rows
  tied at ratio 0.
- The six `small` runs, one per position of `z`, have identical totals
  (106,610 optimal, 90,220 unbounded, 87,500 pivots).

Two claims of the plan's "Rules" that I tested and confirm: `omega` fails
("No usable constraints found") on `a ≤ b`, `a ≠ b ⊢ a < b` when `a b : Var`
and succeeds for `Nat`; and `grind` proves neither of the two sign lemmas.

## Changes to the plan

The plan is generated. Make the changes in `scratch/plan.md.in`, and for
point 4 in the comment of `scratch/Bland.lean`, then run `gen_plan.py`.

### 4. The doc comment of `basisCode` is wrong

It says "bit `v` is set when `v` is basic". The definition puts variable `v`
at bit `n - 1 - v`.

Evidence: with only variable `v` basic, `basisCode d 4` is 8, 4, 2, 1 for
`v` = 0, 1, 2, 3; "bit `v`" would give 1, 2, 4, 8.

Nothing depends on the order of the bits, so correct the comment and keep
the definition (`Bland.lean` lines 647 to 648, plan lines 192 to 193):

```lean
/-- The basic variables below `n`, as a number below `2 ^ n`: its `n` binary
digits, most significant first, say whether `0, 1, …, n - 1` are basic. So
variable `v` is bit `n - 1 - v`. -/
```

The other five definitions say what their comments say.

### 5. How the definitions are marked

The plan (lines 124 to 130) marks three definitions "For the proofs of this
file only" and names three exceptions without saying what the exceptions
get. As written, `PivotStep` and `IsRun` would carry no mark at all. Replace
the last two sentences of that paragraph with:

> - `Dict.direction` (in `Bland.lean`), `basisCode` and `seqCons` (in
>   `SimplexPivotTermination.lean`): "For the proofs of this file only." in
>   the doc comment, and the bullet of `Proofs/SimplifySystem.lean` in the
>   module doc ("… are definitions for the proofs of this file. No main
>   theorem mentions them, and a later file should not either.").
> - `PivotStep` and `IsRun` are shared by the two new files. Mark them as
>   `Proofs/PhaseOneDefs.lean` marks the definitions the phase-one files
>   share: "For the proofs of `Proofs/Bland.lean` and
>   `Proofs/SimplexPivotTermination.lean` only." in the doc comment, and in
>   both module docs "No main theorem mentions them, and a later file should
>   not either."
> - `Dict.VarsBelow` is not internal: it is in the statement of
>   `simplexPivot_terminates_of_varsBelow`. The module doc of
>   `SimplexPivotTermination.lean` says so under a heading of its own, as
>   `PhaseOneDefs.lean` does ("The definitions a reader has to trust"): a
>   reader of that theorem has to read `Dict.VarsBelow`; a reader of
>   `simplexPivot_terminates` does not.

Each of the six is reasonable to keep under these marks. `Dict.direction` is
general and could be public if a second user appears. `PivotStep` and `IsRun`
are shaped for this argument (positions, three sequences) and should stay
internal.

### 6. The base has moved, and two files will say "not proved yet"

`proof/sound` was committed while I worked: 440ae9c and d9a5086, tree clean,
and its `responses.md` says "Branch complete". So the first paragraph of the
plan (lines 3 to 9) is out of date.

**Change:** the tip is `proof/sound`, d9a5086; rebase onto that. The scratch
compiles there unchanged (point 2). The anchors of commit 1 are intact
there: `end RatOrder` is still directly followed by the `signum` heading in
`MapLemmas.lean`, and `evalLinear_nonpos` and `minKey?_filter_eq_none` are
where the plan expects them in `LinearExpr.lean` (`proof/sound` added
`foldr_induction` further up).

On that base, commit 4 makes these sentences false:

- `Proofs/Termination.lean`: the title ("termination, given that
  `simplexPivot` stops"); "It proves two things, and leaves one open."; the
  section "What is not proved" ("it is not proved in this development yet.
  So `Terminates solve` and `Correct solve` are not theorems here"); and the
  doc comment of `terminates_of_simplexPivot` ("it is not proved in this
  development yet").
- `Proofs/Sound.lean`, module doc: "provided `simplexPivot` stops, which is
  not proved yet."

The soundness implementation review already notes that both files "will need
one sentence changed when `proof/bland` lands". The plan forbids edits
outside its named files and does not say who makes this one.

**Change:** add to "Out of scope":

> - The sentences of `Proofs/Termination.lean` and `Proofs/Sound.lean` that
>   say termination of `simplexPivot` is not proved yet. After commit 4 they
>   are out of date. This branch does not edit those files. The final branch
>   rewrites them when it states `solve_correct`. List them in the report.

I prefer that to editing them in commit 4: the final branch has to rewrite
the header of `Termination.lean` anyway, when it states `solve_correct`
there. The cost is that between the two branches those sentences understate
what is proved.

### 7. Verification: the composition, and the import lines

Add to "Verification and report":

> - A check file `docs/process/proof-bland/impl-check/Compose.lean` with the
>   two lines below. Expected: no output. The library does not state
>   `solve_correct` in this branch.

```lean
import Linear
example : Linear.Simplex.Correct Linear.Simplex.solve :=
  Linear.Simplex.solve_correct_of_simplexPivot Linear.Simplex.simplexPivot_terminates
```

And say what the two new files import, which the plan leaves to be inferred:

> - `Proofs/Bland.lean` imports `Linear.Simplex.Proofs.SimplexPivot`.
>   `Proofs/SimplexPivotTermination.lean` imports
>   `Linear.Simplex.Proofs.Bland`. Neither imports a phase-one, phase-two or
>   soundness file.

Evidence that this is enough: the closure of `simplexPivot_terminates` has
constants of `Dict`, `ExceptLemmas`, `Feasible`, `Fuel`, `LinearExpr`,
`MapLemmas`, `Pivot`, `SimplexPivot`, the solver, the spec and the types, and
of no other library file.

### 8. Optional: the first sign lemma is one line from core

Core has `Rat.mul_pos_iff_of_pos_left : 0 < a → (0 < a * b ↔ 0 < b)`, which
the plan's list of needs does not name. With it,

```lean
theorem not_mul_pos_of_pos_of_neg {a b : SimplexNum} (ha : 0 < a) (hb : b < 0) :
    ¬ 0 < a * b :=
  fun h => Rat.not_lt.mpr (Rat.le_of_lt hb) ((Rat.mul_pos_iff_of_pos_left ha).mp h)
```

compiles. The statement is unchanged. I found no shorter proof of
`neg_of_mul_pos_of_nonpos`, and no lemma at d9a5086 that already states
either, or states that the selected key is the least.

Nothing else in the staging, the shared-file rules, the names or the rules
needs changing. The four commits are in dependency order, and every lemma
named under "Needs" exists.

## The planner's three questions

1. **Where the identity lives: `Bland.lean`, as planned.** Only this proof
   uses `Dict.direction` and the identity. The module doc of
   `Proofs/Dict.lean` presents its definitions as ones a reader of later
   theorems has to trust, and an internal definition does not belong in that
   list. Move them when a second user appears.
2. **Keep `simplexPivot_terminates_of_varsBelow` as a stated result.** It is
   what the proof proves, with the fuel named, and it says the fuel depends
   on the dictionary only through a bound on its variable ids. The cost is
   one definition to read, `Dict.VarsBelow`, marked as in point 5. Its doc
   comment should carry the plan's own caveat that `2 ^ N` is not a cost: the
   longest of the 6.96 million runs made 13 pivots.
3. **Two files, as planned.** After the `PivotStep` section the first file
   never mentions fuel or the solver's functions; the second is where they
   come back. Each stays near or under 600 lines.

## What should follow: the final branch

Everything below compiles today, in `SolveCorrectOnSoundLibrary.lean`
against d9a5086, on the three standard axioms. Nothing is left to prove.

```lean
theorem solve_terminates : Terminates solve :=
  terminates_of_simplexPivot simplexPivot_terminates

theorem solve_correct : Correct solve :=
  solve_correct_of_simplexPivot simplexPivot_terminates

def twoPhaseSimplexTotal : TotalSolver :=
  SpecTerminationSanity.totalByDoubling solve solve_correct.terminates solve_correct.monotone

theorem twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver :=
  SpecTerminationSanity.sound_totalByDoubling solve_correct

theorem twoPhaseSimplexTotal_agrees {fuel : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {result : SimplexResult}
    (h : solve fuel domainMap objs constraints = some result) :
    twoPhaseSimplexTotal domainMap objs constraints = result
```

`twoPhaseSimplexTotal_sound` is the end result `SpecTermination.lean` names.
Its statement has three constants: `Sound`, `TotalSolver.toSolver` and
`twoPhaseSimplexTotal`.

What is missing or has to be decided:

1. **A sentence of the sanity file becomes false.**
   `SpecTerminationSanity.lean` says in its header "It adds nothing to the
   specification and no solver depends on it." Once `twoPhaseSimplexTotal`
   is `totalByDoubling solve …`, the shipped total solver runs `firstFrom` of
   that file. Either reword the sentence (for example: "It adds nothing to
   the specification. One construction of it is used by a solver: the port's
   total solver is `totalByDoubling` applied to `solve`."), or move
   `firstFrom` and `totalByDoubling` to a solver file and let the sanity
   file use them from there. I would reword. The spec files are frozen for
   agents, so this is the orchestrator's or the owner's decision.
2. **`twoPhaseSimplexTotal_agrees` is not `totalOf_agrees`**, which is about
   `totalOf`. For the doubling search it is `totalByDoubling_is_an_answer`
   followed by `answer_unique` (three lines, in `Tail.lean.in`), or
   `totalByDoubling_eq_totalOf` followed by `totalOf_agrees`.
3. **I suggest one more theorem**, with no hypothesis and stated with
   `twoPhaseSimplex`, the function that mirrors the Haskell:

   ```lean
   theorem exists_fuel_twoPhaseSimplex_eq_ok (domainMap : VarDomainMap)
       (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
       ∃ fuel, ∀ fuel', fuel ≤ fuel' →
         twoPhaseSimplex fuel' domainMap objs constraints =
           .ok (twoPhaseSimplexTotal domainMap objs constraints)
   ```

   `_agrees` assumes the fueled solver answered. This says outright that the
   total solver's answer is the port's answer from some fuel on. It compiles
   (four lines); the name is not fixed.
4. **The stale sentences of point 6**, in `Proofs/Termination.lean` and
   `Proofs/Sound.lean`, are this branch's to rewrite.
5. **Where they go.** `solve_terminates` and `solve_correct` fit
   `Proofs/Termination.lean`, which then imports
   `Proofs/SimplexPivotTermination.lean` and whose header is rewritten
   anyway. The total solver is a definition a user calls, and it needs the
   termination proof to be defined, so it needs a file that imports the
   proofs; `Solver/TwoPhase.lean` cannot hold it.
6. **It runs.** `#eval` of `twoPhaseSimplexTotal` on three small problems
   gives optimal `[(1, 3), (2, 1)]` (the same as `solve 1000`), "infeasible",
   and "unbounded" with a second objective optimal at `[(1, 1)]`. The final
   branch should keep such runs as `#guard`s or tests. `#print axioms
   twoPhaseSimplexTotal` lists the three standard axioms for the definition
   itself, because the search stops by a classical existence proof; that is
   expected.
7. **For its doc comment**: the search tries fuel 1, 2, 4, …, and the run
   that answers is executed twice, once by the search's test and once to
   return the result. That is a cost, not a correctness matter.

## What I ran and wrote

- No git write. No tracked file edited.
- **One slip.** I probed `scratch/gen_plan.py` with `--help`; it has no such
  option and ran. It rewrote `plan.md` at 03:09 from unchanged inputs: the
  same 27,736 bytes and 577 lines as before, and it reported "6 definitions,
  44 theorems, each listed once". The content is what I had read; only the
  modification time changed.
- **Written in `docs/process/proof-bland/review-scratch/`:**
  `make_solve_correct.py`, `Tail.lean.in`, `SolveCorrectOnSoundLibrary.lean`
  and its `.out`, `SolveCorrect.out`, `Adversarial.lean`,
  `adversarial-results.txt`, `adversarial-out/` (one file per run).
- **Written in the soundness check folder:** `SolveCorrect.lean`, as the
  brief allows. The orchestrator's commit d9a5086 on `proof/sound` picked it
  up; I did not commit it.
- **Builds.** `lake build` in this worktree only. In `lean-phase-one` and
  `lean-sound` I ran `lake env lean` on a scratch file, which reads their
  build output and writes nothing.
- **To repeat**, from this worktree's root unless said otherwise:

      python3 docs/process/proof-bland/review-scratch/make_solve_correct.py
      # from the lean-phase-one root:
      nix develop -c lake env lean <lean-sound>/docs/process/proof-sound/review-scratch/SolveCorrect.lean
      # from the lean-sound root:
      nix develop -c lake env lean <lean-bland>/docs/process/proof-bland/review-scratch/SolveCorrectOnSoundLibrary.lean
      nix develop -c lake env lean --run docs/process/proof-bland/review-scratch/Adversarial.lean hand
      # likewise: small <z>, wide <layout> 0 1, random <seed> <count>

- **Not done.** I did not split the scratch into the four commits to test
  that each builds alone. I did not re-run the planner's `Sanity.lean`.
