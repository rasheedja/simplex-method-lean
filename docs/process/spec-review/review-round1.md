Reviewed commit: bb417a2

Verdict: changes needed

The specification says what it intends to say. I found no must-fix, no input on
which the fixed Haskell violates `Sound`, and no Haskell bug beyond the one
already fixed. I ask for one added field (finding 1), because without it I can
prove a wrong solver `Sound`, and for a file of machine-checked facts beside the
spec (finding 2). Findings 3 to 5 are doc comments.

Evidence is under `docs/process/spec-review/scratch/`. Every Lean file there
compiles with no errors, no warnings, no `sorry`, and only the standard axioms.

| File | What it shows |
| --- | --- |
| `Weak.lean` | A wrong solver proved `Sound`; the proposed field rejects it |
| `Proposed.lean` | `Sound` with the proposed changes applied, ready to paste |
| `Sanity.lean` | Each definition pinned to a checkable statement; facts implied by `Sound`; three wrong solvers rejected; `Feasible` related to textbook feasibility |
| `haskell/Fuzz.hs`, `haskell/fuzz-results.txt` | The Haskell solver checked against the meaning of `Sound` on random problems |
| `haskell/Cases.hs`, `haskell/cases-output.txt` | The hand-written inputs quoted below, with the Haskell answers |
| `haskell/README.md` | How to rebuild and rerun the Haskell evidence |

## Findings

### 1. should-fix. `Sound.optimal` lets the result map give values to variables the problem does not have

Definition: `Sound` (field `optimal`), through `assignmentOf`.

`optimal` reads the result map only through `assignmentOf`, and `Feasible` and
`ObjectiveFunction.value` only look at mentioned variables. Entries for any
other variable are invisible to `Sound`.

Evidence:

- `Weak.lean`, `junkSolver_sound`. Asked to maximise the empty objective under
  no constraints, `junkSolver` answers "optimal at x7 = 42, x99 = -1". It is
  proved `Sound`.
- This is the shape of a real risk in this code base. In the Haskell,
  `displayResults` leaves the objective row in the map (key: the solver's
  internal objective variable; value: the objective value). The only thing
  that removes it is one line of `postprocess`,
  `M.restrictKeys unappliedVarVals originalVars`. I deleted that line in a
  scratch copy and ran the fuzzer: all 139,481 optimal answers carried a key
  the problem does not mention, and no check derived from the current `Sound`
  failed (`haskell/fuzz-results.txt`, last section). So a port that forgets the
  filter would differ from the Haskell in every optimal answer and still be
  proved `Sound`. The bug already fixed on the Haskell branch was this same row
  leaking under an id that happened to be mentioned.

A map entry `7 ↦ 42` is a claim that x7 is 42 in the optimal solution, and the
README promises that the map "contains values for original decision
variables". I count a claim about a variable that does not exist as an untrue
answer, so it belongs in soundness.

Proposed change: add one field to `Sound`, after `optimal`.

```lean
  /-- An optimal answer assigns values only to variables the problem mentions. -/
  keys : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    ∀ r ∈ result.objectiveResults, ∀ varValMap, r.outcome = .optimal varValMap →
    ∀ var ∈ varValMap, Mentions objs constraints var
```

It compiles as written (`Proposed.lean`). `Weak.lean`,
`junkSolver_not_soundWithKeys`, proves it rejects the junk solver. The fixed
Haskell satisfied it on every fuzz case. In the port it costs one lemma about
the `restrictKeys` stand-in.

I do not propose the converse (every mentioned variable is a key). The Haskell
omits non-basic variables and the README says so.

### 2. should-fix. Put a file of checked facts beside the spec (no change to `Spec.lean`)

Definition: all of them.

The spec is the one file Lean cannot check, and its main reader is not a Lean
expert. Most questions that reader should ask can be answered by a theorem
instead of by trust: is `evalLinear` really the sum, which way does `NoWorse`
point, can a solver satisfy `Sound` by hedging, does `Sound` reject anything at
all. A file of such theorems does not enlarge what has to be trusted. It turns
"I read the fold and I think it is a sum" into "Lean checked that it is a sum".

Evidence: `Sanity.lean` is that file, already written and compiling. Contents:

- `evalLinear_eq_sum`: the value is the sum of `coefficient * x var` over the
  entries. A worked example: `{1 ↦ 2, 2 ↦ -3}` evaluates to `-3 * x 2 + (2 * x 1 + 0)`.
  A key with coefficient 0 contributes 0.
- `Holds`, `NoWorse`, `Beats`: one line each, restating the definition for each
  constructor, proved by `Iff.rfl`.
- `Contains` for `unbounded`, `nonNegative`, `boundedRange`; a domain with lower
  bound above upper bound contains nothing.
- `assignmentOf_of_not_mem`, `domainOf_of_not_mem`: absent means 0, absent means
  unbounded.
- `results_nil_of_infeasible`: a sound solver's "infeasible" answer carries no
  objective results. `Types.lean` says "(empty if infeasible)" and `Sound` does
  not say it outright; this shows it follows.
- `not_isUnbounded_of_isOptimal`: "optimal" and "unbounded" exclude each other.
- `not_sound_alwaysInfeasible`, `not_sound_alwaysUnbounded`,
  `not_sound_noResults`: three wrong solvers are not `Sound`, so the spec is not
  vacuous.
- `feasiblePlain_of_feasible` and `empty_domain_of_unmentioned_var_ignored`:
  see finding 4.
- `same_entries` and `not_equal`: `=` on maps is stricter than "same entries",
  which matters for `Sound.objectives` (see "Lean pitfalls" below).

Proposed change: add it as `Linear/Simplex/SpecSanity.lean` (drop the review
header, keep the theorems), import it from `Linear.lean`, and point to it from
the header comment of `Spec.lean`. If finding 1 is accepted, move `junkSolver`
and `junkSolver_not_soundWithKeys` in as a fourth rejected solver.

### 3. nit. `Sound` does not say what it leaves open

Definition: `Sound` (doc comment).

Three things are deliberately unconstrained, and only one of them is written
down anywhere (`none`, in the comment on `Solver`). The contents of
`feasibleSystem` are the one a reader could miss: `junkSolver` in `Weak.lean`
returns a `FeasibleSystem` in which variable 5 is at once the only slack
variable (listed twice), the only artificial variable and the objective
variable, and it is `Sound`.

I do not propose constraining the payload. It describes the transformed
problem, and the transforms are not returned, so nothing about it can be stated
in terms of the caller's problem. If `findFeasibleSolution` and
`optimizeFeasibleSystem` stay public, they deserve their own statement later.

Proposed change: the doc comment only.

```lean
/-- Every answer the solver gives is true.

Not claimed: that the solver answers at all (`none` is always allowed); which
optimal point is reported when several exist; anything about the contents of
`feasibleSystem` beyond `none`/`some` (it describes the solver's internal,
transformed problem, not the caller's). -/
```

### 4. nit. `Feasible` should say that "mentioned" spans every objective of the call, and what follows

Definition: `Feasible`, `Mentions` (doc comments).

The definition is right and faithful (see "Design" below). The comment leaves
two consequences for the reader to work out. The Haskell agrees with both
(`haskell/cases-output.txt`):

- A1: domain map `{7 ↦ [1, 0]}`, no objectives, no constraints. Answer:
  feasible. The empty domain of a variable nobody mentions is ignored.
  `Sanity.lean`, `empty_domain_of_unmentioned_var_ignored`, is the same fact
  about `Feasible`.
- A2: the same, plus the objective `Max {7 ↦ 0}`. Answer: infeasible.
- A3: objectives `[Max x1, Max x7]`, x1 in [0, 5], x7 in [1, 0]. Answer:
  infeasible for the whole call, so the first objective gets no result because
  of a variable only the second one mentions.

Proposed change: the doc comment only.

```lean
/-- `x` is a feasible point of the problem: every constraint holds and every
mentioned variable is within its domain.

"Mentioned" means a key of some constraint or of any objective passed in the
same call (see `Mentions`). So all objectives of a call share one feasible set,
and a bound on a variable that only an objective mentions is enforced.

The domain of a variable that the problem never mentions is ignored, even an
empty one (lower bound above upper bound). That case aside, this is textbook
feasibility: `feasiblePlain_of_feasible` in `SpecSanity.lean`. -/
```

Drop the last sentence if finding 2 is declined.

### 5. nit. `none` covers more than running out of fuel

Definition: `Solver` (doc comment).

The comment says `none` means "ran out of fuel". By the port plan
(`docs/process/port-algorithm/plan.md` on `port/algorithm`, rules 4 and 10),
every Haskell `error` call becomes `throw (.impossible ..)` and
`solve fuel = (twoPhaseSimplex fuel ..).toOption`, so `none` also means "reached
a state the Haskell treats as impossible".

Proposed change:

```lean
/-- The shape of `twoPhaseSimplex`, without logging. `none` means no answer: the
solver ran out of fuel, or reached a state the Haskell treats as impossible (an
`error` call). A solver proved terminating never returns it. -/
```

## The questions in the brief

### Too weak

Apart from finding 1 and the payload in finding 3, I could not build a wrong
solver that is `Sound`, and I can say why. Once a solver answers:

- "feasible" and "infeasible" exclude each other, and so do "optimal" and
  "unbounded" for one objective (`not_isUnbounded_of_isOptimal`), so each
  verdict is forced by the problem;
- `objectives` forces one result per requested objective, in order, each naming
  that objective;
- an "infeasible" answer cannot carry results (`results_nil_of_infeasible`).

What is left open is which optimal point is reported (legitimate), extra map
entries (finding 1), the payload (finding 3) and not answering (accepted).

### Too strong

None found. For each behaviour the brief lists I read the Haskell, wrote the
case by hand (`haskell/Cases.hs`: A1 to A4 unmentioned variables, B1 omitted
non-basic variable, B2 zero-coefficient key, B3 variable missing from the
domain map, B4 bound on an objective-only variable, C1 and C2 constant
constraints, D1 the fixed collision, E1 no objectives) and then fuzzed.

The fuzzer compares the solver with the meaning of `Sound`, using exact
Fourier-Motzkin elimination as an independent reference. It generates what the
repository's property test leaves out: zero coefficients, empty left-hand
sides, all-zero constraints, every domain shape including empty ones, domain
entries for unmentioned variables, sparse ids and id 0.

| Solver | Cases | Failures |
| --- | --- | --- |
| fixed branch | 8,000,000 | 0 |
| fixed branch, negative ids | 500,000 | 0 |
| fixed branch, up to 6 variables and 10 constraints | 4,000 | 0 (3 undecided: the reference timed out) |
| unfixed `master` | 1,000,000 | 26, all the known id collision |

No `error` call was reached and no answer took more than 5 seconds. The first
version of the fuzzer found nothing on `master` either, so I strengthened the
generator until it caught the known bug before trusting the clean runs.

Limits: this is random testing of small problems, not a proof. It ran with
`Var = Int`. Rerun it on `refactor/var-natural` when that lands (delete the
`negative` profile first).

### Says something other than intended

No. Each definition against its comment:

| Definition | Checked | How |
| --- | --- | --- |
| `evalLinear` | Sum of `coeff * x var` over entries; fold order cannot matter; zero-coefficient keys add 0; depends only on the keys | `evalLinear_eq_sum`, `evalLinear_insert`, `evalLinear_congr`, examples |
| `assignmentOf` | Absent variable is 0 | `assignmentOf_of_not_mem` |
| `Holds` | Each relation | `Iff.rfl` examples |
| `Contains` | Bounds are inclusive; `none` is no bound | `contains_*`, `not_contains_of_lt` |
| `domainOf` | Absent variable is unbounded | `domainOf_of_not_mem`, `contains_unbounded` |
| `Mentions` | Key membership, zero coefficients included; equals `collectAllVars` | `#print`; fuzz |
| `Feasible` | Textbook feasibility except for one case | `feasiblePlain_of_feasible`; cases A1 to A4 |
| `NoWorse`, `Beats` | Direction for `max` and for `min` | `Iff.rfl` examples |
| `IsOptimal`, `IsUnbounded` | Mutually exclusive | `not_isUnbounded_of_isOptimal` |
| `Sound` fields | Quantifier scope as written | `#print Sound` |

Lean pitfalls:

- `var ∈ map` on a `TreeMap` is "the key is present" (`contains`). The orders on
  `Int` and `Nat` are lawful, so "same key" means equal.
- `getD` returns the fallback exactly when the key is absent.
- `foldl` runs in ascending key order. `evalLinear_eq_sum` shows the order does
  not matter.
- The spec contains no division.
- The only coercion is `isSome` from `Bool` to `Prop`. `#print` shows `= true`.
- Three things are called `unbounded`: the `VarDomain`, the outcome constructor
  and the field of `Sound`. Lean picks by type, and a wrong pick would be a type
  error, not a silent change of meaning. `domainOf_of_not_mem` confirms the one
  in `domainOf` is the domain.
- `objectives` compares `TreeMap`s with `=`. That is equality of the underlying
  trees, not "same entries": `Sanity.lean` has two maps with the same entries
  (`same_entries`) that are not equal (`not_equal`), because they were built in
  a different order. The field is satisfiable because the Haskell hands back
  the objective it was given (`ObjectiveResult origObj ..`). The port must do
  the same and not rebuild the map.
- Assignments are rational-valued, so "no feasible point" means no rational
  one. For linear constraints with rational data that is the same as no real
  one.

### Design

`Feasible` depending on the objective list is not a problem. It is forced. I
tried the two alternatives; the Haskell contradicts both.

- Textbook feasibility (every variable within its domain, no `objs`). Case A1:
  the Haskell says feasible, the textbook says infeasible. Case A4: domain map
  `{1 ↦ x ≥ 0, 9 ↦ x ≥ 3}`, `Max x1` subject to `x1 ≤ 3`. The Haskell answers
  `{1 ↦ 3}`. Variable 9 is never mentioned and gets no entry, so the reported
  point has x9 = 0, outside its domain. A correct answer would fail the spec.
- Enforcing only the domains of the variables that the constraints and the
  objective at hand mention. Case A3 contradicts it.

Objective-only variables cannot be left out either: in case B4 (`Max x1`, x1 in
[0, 5], no constraints) the bound is all that makes the answer 5 and not
"unbounded".

`feasiblePlain_of_feasible` states how little the dependence matters. If no
unmentioned variable has an empty domain, every `Feasible` point agrees on all
mentioned variables with a textbook-feasible point, so constraint and objective
values are the same.

Missing from soundness: the key condition of finding 1. Nothing else.

A cleaner statement: no. I considered one predicate "this result is correct for
this problem" in place of five fields, and a `Problem` record in place of three
repeated arguments. Both only rearrange. Five short fields with a sentence each
are easier for a non-expert to check one at a time.

### Provability

Nothing in the statement is needlessly hard. Four things to plan for:

- The fold in `evalLinear` is not an obstacle. `Sanity.lean` has the bridge to a
  list sum (`evalLinear_eq_sum`), `evalLinear_insert` and `evalLinear_congr`,
  about 50 lines together, without Mathlib. They can seed the
  "linear-expression lemmas" step. Std in v4.36.0 has what they need
  (`foldl_eq_foldl_toList`, `toList_insert_perm`, `toList_map`, `toList_filter`,
  `getElem?` lemmas for `insert`, `erase`, `alter`, `map`, `filter`). It has no
  value lemmas for `mergeWith`; the port's `alter`-based stand-ins already
  avoid it.
- `objectives` is `rfl` as long as the port passes each objective through
  untouched.
- `keys` (finding 1) is one lemma about the `restrictKeys` stand-in.
- `Sound.infeasible` has one branch that is not about infeasibility. In
  `runPhaseOne`, when `simplexPivot` reports the phase-one objective unbounded,
  the Haskell logs "could not pivot" and returns `Nothing`, which
  `twoPhaseSimplex` reports as infeasible. That state is impossible: the
  phase-one objective is minus a sum of non-negative variables, so it cannot
  exceed 0. But it is not an `error` call, so under the port plan it stays an
  answer, and the soundness proof has to show the branch is unreachable. That
  needs the lemma `Sound.unbounded` needs anyway (an unbounded pivot gives
  feasible points with arbitrarily large objective) plus the fact that the
  phase-one objective row equals minus the sum of the artificial variables on
  every solution. The alternative is to make that branch an `error` in the
  Haskell, like the "Objective RHS is positive" case beside it. Then the port
  throws, `solve` returns `none`, and the obligation moves to the termination
  spec with the other impossible states.

### `Var` as `Nat`

Nothing in `Spec.lean` depends on `Var` being `Int` or `Nat`. The spec does no
arithmetic and no comparison on `Var`; it only looks keys up. The definitions
elaborate unchanged over `Nat`, the order instances the map lemmas need exist
for both, and the scratch files use only numerals.

`Sound` has no "ids are positive" precondition and does not need one. The
README still says ids are positive, but the fuzzer included id 0 in two of its
id pools and found nothing.

## Haskell

No bug found on the fixed branch. Two observations, neither a wrong answer:

- The phase-one "could not pivot" branch reports "infeasible" for a state that
  cannot occur, where its neighbours call `error` (see "Provability"). If a
  future change made it reachable, the solver would report a wrong answer
  instead of failing loudly.
- Ignoring the domain of an unmentioned variable is a decision, not an
  accident, and the spec follows it. Cases A1 to A3 show its edge: an
  unsatisfiable domain entry is ignored until some objective or constraint in
  the same call mentions the variable, and then the whole call is infeasible.
