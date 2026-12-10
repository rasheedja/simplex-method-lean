# Plan review, round 2: `proof/simplify-system`

**Verdict: agree.**

I read `plan-response-round1.md` and "Revision 2" of `plan.md`. Revision 2
takes each change of round 1 as proposed:

| Round 1 point | Revision 2 | Result |
|---|---|---|
| 1, binders of items 4 and 5 | 1 | as proposed |
| 2, the filter of item 5 | 2 | as proposed; the doc comment is a good place for it |
| 3, route for item 1 | 3 | as proposed; all the named lemmas are in `scratch/Prove.lean` |
| 4, `evalLinear_eq_sum` and `mem_mapAccumL_snd` | 4 | as proposed |
| 5, item 2 stays an equality of maps; the corollary | 5 | as proposed |
| 6, nothing to change | none | fine |
| 7, item 6 | 6 | kept with the note; fine |
| 8, shared files and the import | 7 | as proposed |

Leaving the contents list in the header of `MapLemmas.lean` alone is the right
call for the merge. The first paragraph of the plan still says "touches
different files", but Revision 2 overrides it, so nothing needs editing.

Two notes. Neither is a change to the plan.

1. **`mem_mapAccumL_snd` in `scratch/Prove.lean` is stated for `Type` only**
   (`{σ α β : Type}`). In `MapLemmas.lean` it should use the section's
   variables (`{σ : Type u} {α : Type v} {β : Type w}`), like its neighbours.
   The proof does not change.
2. **`scratch/search.out` was written after round 1 was handed in.** The
   counts in round 1 came from a first run of `Search.lean`, whose output I
   read in full. The file is from a second run, which adds one `#eval` (the
   root keys of the two equal-as-list maps) and two comments. It has finished
   and agrees with round 1: 313,111 systems, 0 failures of items 1, 4, 5 and
   6, 114,424 systems with a contradiction, root keys 1 and 2, item 3 true on
   96 constraints. I removed one line from the file, a "SQLite database is
   busy" message from `nix`, caused by running another check at the same time.
