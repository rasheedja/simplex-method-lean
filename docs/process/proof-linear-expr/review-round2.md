Reviewed commit: 3de7720

# Review, round 2: the fix round

**Verdict: approve.**

All six findings of round 1 are applied as proposed, and no existing statement
changed. One new nit came out of the re-check (below); it is optional and
touches no map the project uses.

Evidence is `review-scratch/Round2.lean`
(`nix develop -c lake env lean docs/process/proof-linear-expr/review-scratch/Round2.lean`:
exit 0, no errors, no warnings). No tracked file was edited and no git writes
were made.

## What was checked

| Check | Result |
|---|---|
| Each of the 13 proposed statements, written as in `review-round1.md` and closed by the library lemma | all 13 typecheck (`Round2.lean:22-68`) |
| `@[simp]` on the five proposed as `simp`, and on none of the other eight | as proposed |
| `git diff a7cfde0..3de7720 -- Linear/` | 13 theorems added; `autoImplicit false` and `universe u v w x` in both files; the only removed lines are five lines of module doc, reworded. No theorem or definition line is removed or changed |
| The 95 agreed statements of round 1 (`Statements.lean`, unedited) | still typecheck, no errors |
| Files outside `Proofs/` under `Linear/`, `Linear.lean`, `Test/` | unchanged since a7cfde0 |
| The goals round 1 recorded as stuck: three lookups, four `map` goals, the `unapplyTransformToVarMap` goal | all close with `simp` (`Round2.lean:72-90`) |
| Optimality end to end (`evalLinear expr y ≤ 0` for `y ≥ 0` when nothing can enter) | five lines from the library alone (`Round2.lean:93`) |
| The five `evalLinear_map_*` lemmas with `evalLinear_map_id` and `evalLinear_map_zero` present | still fire on the solver's lambdas (`Round2.lean:103`) |
| Each of the 53 `@[simp]` lemmas given to bare `simp` | 52 close; see the nit |
| Axioms, all 258 constants of the two modules | only `propext`, `Classical.choice`, `Quot.sound` |
| Forbidden words in `Linear/` and `Linear.lean` | no hits |
| `lake build`, `lake build Test` | succeed, no warnings |
| `impl-check/Usage.lean`; `impl-check/Axioms.lean` against `axioms.out` | exit 0; identical |
| Build time | `MapLemmas.lean` 0.36 s, `LinearExpr.lean` 0.35 s |

The report's "Fix round 1" section is accurate, including its three stated
differences. `evalLinear_nonpos` is proved from the spine instead of through
`evalLinear_map_neg`; the statement is the proposed one. The edit to
`impl-check/Axioms.lean` is the 13 generated lines.

`review-scratch/SimpSet.lean` now gives seven errors, as the report says. They
are the `fail_if_success` lines that recorded round 1's negative results, and
they fail because the fix works. I left the file as the round 1 record;
`Round2.lean` has the same goals as positive checks.

## Finding

### 1. nit: `getElem?_insertWith_self` under bare `simp` with an abstract comparator

**Location.** `MapLemmas.lean`, `getElem?_insertWith` and
`getElem?_insertWith_self`.

**Evidence.** My check of every `@[simp]` lemma against bare `simp` still names
this one. The cause is not the one of round 1's finding 1. With `cmp` a
variable that has only `TransCmp`, `simp` takes the general
`getElem?_insertWith` first and stops at
`¬cmp k k = .eq → m[k]? = some (m[k]?.elim new (f new))`, because it has no
`simp` lemma for `cmp k k` there (`Round2.lean`, last section). With a lawful
comparator it closes: `Var` and `ConstraintKey`, the only key types the solver
uses, both do.

A correction to round 1: I diagnosed that check's one failure on the `Var`
instance, which was finding 1 and is fixed. The check itself runs on the
generic statement, which fails for this second reason. Round 1's "the
exception is finding 1" was therefore incomplete.

**Change (optional).** `@[simp high]` on `getElem?_insertWith_self`, so it is
tried before the general lemma. With it the abstract case closes too
(`Round2.lean`, last example). Only a proof about `insertWith` over an
arbitrary comparator would notice the difference.
