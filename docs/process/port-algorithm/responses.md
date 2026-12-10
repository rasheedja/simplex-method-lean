# Orchestrator triage of review round 1 (commit afd5430)

Reviewer verdict: approve, no must-fix, no should-fix. Lean and Haskell were run side by side
on 105,260 cases with byte-identical output; 28 of 29 mutants are caught by the guards and the
survivor is an equivalent mutant.

| # | Finding | Decision |
|---|---|---|
| 1 | The two `alter` bodies use anonymous matchers that `rw` cannot restate | **No change.** The bodies are fixed by the agreed plan and every lemma still goes through. The first proof branch proves the access lemmas once (lifting `review-scratch/Prove.lean`) and does not unfold these functions again. If that branch finds the cost higher than the review measured, switching to `Option.elim` is revisited there. |
| 2 | `tableauInDictionaryForm` docstring does not record the zero-coefficient departure | **Deferred** to the first proof branch that touches `Util.lean`; a one-sentence doc change does not justify its own implementor and review round. |

Carried forward for proof authors: `firstKindCount > 1` in `repeatsFirstKind` is redundant;
proof files must open `Linear.Simplex` to name `Std.TreeMap ConstraintKey _`; write
`Std.TreeSet Var compare` when a statement applies `++` to a set or map binder.

**Branch complete** (pending rebase onto the final `spec-review`).
