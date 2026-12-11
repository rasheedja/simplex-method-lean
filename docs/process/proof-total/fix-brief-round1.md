# Fix round 1 (final branch)

Your work is committed as 71bb5e0 and approved: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/review-round1.md`.
Triage: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/responses.md`. Apply, exactly as the review proposes unless noted:

1. **Finding 1**, with this wording for the opening (the commit is on a local
   branch of the Haskell repository, not merged or pushed):

   ```
   The solver is a port of the Haskell library `simplex-method` as it was at
   commit `7e29aee` of its branch `fix/objective-var-id-collision` (not yet
   merged when this was written). It ports the modules `Linear.Simplex.Types`,
   `Linear.Simplex.Util` and `Linear.Simplex.Solver.TwoPhase`, function for
   function, without the logging. The fourth module, the pretty-printer
   `Linear.Simplex.Prettify`, is not ported.
   ```

   and "variable ids are `Nat` where the Haskell, at that commit, has `Int`."
2. **Finding 2**: the replaced bullet, the `import Linear`-only snippet, and a
   new test file `Test/Readme.lean` (imported by `Test.lean`, **not**
   importing `Test.Support`) containing exactly the snippet's lines, so the
   build checks what the README shows. Say in the README that
   `Test/Readme.lean` holds it.
3. **Findings 3, 4, 5, 6** as proposed.
4. **Finding 7**: the generator change, rerun, and the report's table.
5. **Outsider items 2, 3, 4** as README additions: the `leanchecker` loop
   under "Building and testing" (run it and keep its output under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/`); the
   sentence that a variable is mentioned when it is a key, even with
   coefficient 0; the sentence that with `elan` installed `lake build` and
   `lake build Test` work without nix (confirm it from a clean copy first; if
   you cannot run without nix here, say so in the report and leave the
   sentence out).
6. Not to be added: any URL, any licence text.

No statement, definition or proof changes. No git writes. Nothing edited
except `README.md`, `Test/Total.lean` (regenerated), the new
`Test/Readme.lean`, `Test.lean`, the generator and `report.md`.

Finish with a clean-directory `nix develop -c lake build` and
`lake build Test`, append a "Fix round 1" section to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/report.md`, write the
single line `done` to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/fix-round1.done`, and stop.
