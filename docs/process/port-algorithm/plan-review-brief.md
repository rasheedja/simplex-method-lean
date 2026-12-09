# Brief: review a plan

You are the plan reviewer. Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/plan.md`. It plans a function-for-function
port of a Haskell two-phase simplex solver to Lean 4 (no proofs yet; proofs of
soundness against `Linear/Simplex/Spec.lean` come in later branches and will
be written against the ported code).

Read the Haskell at `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix/src/Linear/Simplex/` (`Types.hs`, `Util.hs`,
`Solver/TwoPhase.hs`) and its tests, and the Lean so far in this worktree
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port`: `Linear/Simplex/Types.lean`, `Spec.lean`). Lean is 4.36.0,
no Mathlib; run it with `nix develop -c lake env lean <file>` from the
worktree root. Scratch files go in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/scratch/`.

Decide whether two implementors could carry the plan out as written and end
up with a faithful port that later proofs can be built on. In particular:

1. **Translation rules.** Is `error` -> `throw` in `Except` the right choice,
   compared with pure functions returning a fallback, given that later proofs
   must reason about folds over these functions (`removeArtificialBasics`
   folds `pivot`)? Is the fuel design right? Anything in the Haskell whose
   order or laziness semantics the rules do not cover (laziness matters: the
   Haskell `where` bindings in `runPhaseOne` are lazy and some contain
   `error`; a strict `Except` translation must not throw where the Haskell
   would not have forced the value).
2. **Std API reality.** Check that what the plan assumes exists in Lean
   4.36's `Std.TreeMap`/`TreeSet` (min entry, filter, map, fold directions,
   merge, alter, erase, an `Ord` on `Rat`, ordering on pairs). Name anything
   missing. Is ordering maps through `toList` workable as a `TreeMap` key, and
   is there a simpler faithful way to port `simplifySystem`?
3. **Provability.** Will definitions written under these rules be pleasant to
   prove things about? Suggest changes that cost nothing in fidelity.
4. **Split and signatures.** Is the A/B ownership split workable, are the
   pre-agreed signatures right and sufficient for B?
5. **Tests.** Is "expected values come from running the Haskell, whole
   `SimplexResult` compared" achievable and sufficient to catch a porting
   mistake? Gaps in the coverage list?
6. Anything the plan gets wrong about the Haskell.

Read-only apart from the scratch folder; no git writes.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/plan-review-round1.md`: verdict (`agree` / `changes needed`), then
numbered points with evidence (file:line or a scratch file) and the change to
the plan you propose. Do not invent points. Then stop. The orchestrator
answers in `plan-response-round1.md` and prompts you again.
