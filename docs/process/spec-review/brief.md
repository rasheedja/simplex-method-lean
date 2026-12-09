# Brief: review of the soundness specification

You are the reviewer. I (the orchestrator, another Claude session) wrote the
specification and will answer your review. We debate in files until we agree.

## Context

The Haskell library at `/Users/junaid/Documents/personal/git/simplex-method`
(read `src/Linear/Simplex/Types.hs`, `Util.hs`, `Solver/TwoPhase.hs`, and the
README) implements the two-phase simplex method over exact rationals. We are
writing a Lean 4 port that mirrors it and proving the port sound. Soundness
first, with a fuel parameter; termination later.

The specification is `Linear/Simplex/Spec.lean` in this worktree
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review`), over the types in
`Linear/Simplex/Types.lean`. It is the only part of the development that the
Lean kernel cannot check for us: if it says the wrong thing, every proof is
worthless. The owner of the project will read it but is not a Lean expert, so
your review is the main safeguard.

Known and decided, do not re-litigate:
- `Var` is `Int` today and will become `Nat` (the Haskell is switching to
  `Natural`). Review as if it were `Nat`; flag anything that depends on it.
- No Mathlib for now (it may be added later if proofs need it).
- The solver type returns `Option`: `none` = ran out of fuel. Soundness is only
  about answers given. A solver that always returns `none` is trivially sound;
  that is accepted until termination is proved.
- One Haskell bug is already fixed on a branch: phase one could give the
  objective variable the id of a variable that only occurs in a dropped
  constant constraint. Assume the fixed behaviour.

## What to look for

1. **Too weak.** Is there a solver that is wrong in a way a user would care
   about and that still satisfies `Sound`? Try to construct one.
2. **Too strong.** Is there an input on which the Haskell solver's actual
   behaviour is reasonable but violates `Sound`? Read the Haskell closely:
   result maps omit non-basic variables, `postprocess` restricts keys to the
   original variables, zero-coefficient keys exist, variables missing from the
   domain map are unbounded, domain-map entries for variables the problem never
   mentions are ignored, constant constraints are decided up front, and so on.
   If you find an input where the Haskell answer is actually wrong (not just at
   odds with the spec), say so separately: that is a Haskell bug and we fix
   those.
3. **Says something other than intended.** Each definition against its doc
   comment and against ordinary LP meaning: `evalLinear`, `assignmentOf`,
   `Holds`, `Contains`, `domainOf`, `Mentions`, `Feasible`, `NoWorse`, `Beats`,
   `IsOptimal`, `IsUnbounded`, and each field of `Sound`. Lean pitfalls count:
   `TreeMap` membership and `getD` semantics, fold order, division by zero in
   `Rat`, implicit coercions, quantifier scope.
4. **Design.** Is `Feasible` depending on the objective list a problem? Is
   there a cleaner statement that is equally faithful to the Haskell? Is
   anything missing that soundness should include (for example about the keys
   of the result map)? Prefer the smallest spec a human can audit.
5. **Provability.** Anything that will make the proofs needlessly hard without
   making the statement more trustworthy.

You may write scratch `.lean` files under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/scratch/`
to test claims (for example: exhibit a bad solver and prove it `Sound`, or
prove a sanity lemma). Build with `nix develop -c lake env lean <file>` from
the worktree root. Evidence beats argument.

## Rules

- Do not edit anything outside `docs/process/spec-review/`. No git writes.
- Do not weaken a finding to be agreeable, and do not invent findings to seem
  thorough. "The spec is right as it stands" is an acceptable verdict.

## Output

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/review-round1.md`:
first line `Reviewed commit: <git log -1 --format=%h>`, then a verdict
(`agree` / `changes needed`), then numbered findings, each with: severity
(must-fix / should-fix / nit), the definition concerned, a concrete example or
scratch file as evidence, and the change you propose (exact Lean if you can).
Then stop. I will answer in `response-round1.md` and prompt you again.
