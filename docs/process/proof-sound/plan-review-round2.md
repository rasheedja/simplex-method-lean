# Plan review, round 2

**Verdict: agree.** Revision 2 of `plan.md` takes every point of round 1 as
proposed, and nothing in it contradicts the rest of the plan. The implementor
can start once the merged base exists. Three notes for the implementor brief;
none needs another round.

1. **`Hkeys.lean` is not all of Revision 2.** It has item 2 (the weaker
   hypothesis) only. It still has the old name `of_feasiblePoint_phase2` and
   the joint `twoPhaseSimplex_optimal`, and the doc comment of
   `objectiveVar_not_mem` still says "keys are reserved". So that the source
   and the plan agree I wrote `review-scratch/Revision2.lean` (from
   `Hkeys.lean` by `make_revision2.py`): items 2 and 3 applied and that doc
   comment corrected. It compiles on my merged copy; `solve_sound` and
   `solve_correct_of_simplexPivot` keep the standard axioms
   (`Revision2.out`). **Use `Revision2.lean` as the source, not `Hkeys.lean`.**

2. **The statements item 3 creates**, which the plan does not write out and
   which are main:

   ```lean
   theorem twoPhaseSimplex_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
       {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
       (hm : r.outcome = .optimal m) :
       IsOptimal dm objs cs r.objectiveFunction (assignmentOf m)

   theorem twoPhaseSimplex_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
       {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
       (hm : r.outcome = .optimal m) : ∀ var ∈ m, Mentions objs cs var
   ```

   Both are projections of the old joint statement, which stays as a lemma
   because `postprocess_eq_optimal` gives the two together. I called it
   `twoPhaseSimplex_optimal_and_keys`; that name is not fixed. The main
   theorems of part 2c are now six, and the statements check covers six.

3. **What in `Revision2.lean` is not library text.** It is one file with
   `import Linear`; the split into three files and their imports are as in
   the plan (I built that split in round 1). Its last section, two `example`s
   for `findFeasibleSolution` followed by `optimizeFeasibleSystem` and two
   `#print axioms` lines, is the reviewer's illustration of point 5 and is
   not part of the plan. The eight `hkeys` lines were replaced mechanically
   and run past 100 columns; rewrap them.

One thing to do when the real base is there: my merged tree was a throwaway
copy with `Linear.lean` resolved by hand. Compile `Revision2.lean` once on the
real base before the implementor starts,

    nix develop -c lake env lean docs/process/proof-sound/review-scratch/Revision2.lean

Expected: the two axiom lines and nothing else.

I checked nothing else again in this round. No tracked file was edited and no
git write was made; the new files are `make_revision2.py`, `Revision2.lean`
and `Revision2.out` in `review-scratch/`.
