"""Reviewer's check for plan-review-round2.md: Revision 2 of the plan, all of it, applied to
the scratch. Takes review-scratch/Hkeys.lean (Revision 2 item 2, written by make_hkeys.py) and
applies item 3: the rename `of_feasiblePoint_phase2` -> `holds_of_feasiblePoint_phase2` and the
split of `twoPhaseSimplex_keys` off `twoPhaseSimplex_optimal`. Also corrects the one doc
comment that item 2 makes false. Writes review-scratch/Revision2.lean; compile it on the
merged libraries. Run from the lean-sound worktree root, after make_hkeys.py."""
HERE = "docs/process/proof-sound/review-scratch/"
s = open(HERE + "Hkeys.lean").read()

def sub(a, b, n):
    global s
    assert s.count(a) == n, (a, s.count(a))
    s = s.replace(a, b)

# item 3, the rename: one statement, two uses
sub("of_feasiblePoint_phase2", "holds_of_feasiblePoint_phase2", 3)
# the doc comment that the weaker hypothesis makes false
sub("/-- An objective whose keys are reserved does not have the objective variable as a key. -/",
    "/-- An objective whose keys are reserved or are keys of a constraint does not have the\n"
    "objective variable as a key. -/", 1)
# item 3, the split: the joint statement stays as a lemma, the two fields get a name each
sub("""/-- **`Sound.optimal` and `Sound.keys`.** -/
theorem twoPhaseSimplex_optimal (h""",
    """/-- `Sound.optimal` and `Sound.keys` together: `postprocess_eq_optimal` gives both at once. -/
theorem twoPhaseSimplex_optimal_and_keys (h""", 1)
sub("""/-- **`Sound.unbounded`.** -/""",
    """/-- **`Sound.optimal`.** -/
theorem twoPhaseSimplex_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) :=
  (twoPhaseSimplex_optimal_and_keys h hr hm).1

/-- **`Sound.keys`.** -/
theorem twoPhaseSimplex_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) : ∀ var ∈ m, Mentions objs cs var :=
  (twoPhaseSimplex_optimal_and_keys h hr hm).2

/-- **`Sound.unbounded`.** -/""", 1)
sub("optimal := fun _ _ _ _ hs _ hr _ hm => (twoPhaseSimplex_optimal (solve_eq_some_iff.mp hs) hr hm).1",
    "optimal := fun _ _ _ _ hs _ hr _ hm => twoPhaseSimplex_optimal (solve_eq_some_iff.mp hs) hr hm", 1)
sub("keys := fun _ _ _ _ hs _ hr _ hm => (twoPhaseSimplex_optimal (solve_eq_some_iff.mp hs) hr hm).2",
    "keys := fun _ _ _ _ hs _ hr _ hm => twoPhaseSimplex_keys (solve_eq_some_iff.mp hs) hr hm", 1)
open(HERE + "Revision2.lean", "w").write(s)
print("written: Revision2.lean,", s.count("\n"), "lines")
