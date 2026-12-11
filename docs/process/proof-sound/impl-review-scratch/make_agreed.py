"""Implementation review, point 2. Writes impl-review-scratch/Agreed.lean: the agreed statements
(review-scratch/Revision2.lean, which is the plan with all of Revision 2 applied and which the
kernel checked before the implementation existed), compiled WITHOUT the three new library
modules, followed by a dump of the type of every theorem it declares. The same dump of the
library's theorems is in Closure.out; compare.py compares the two. `foldr_induction` is taken
out of the scratch because the library's `LinearExpr.lean` now has it; it is compared as text.
Run from the lean-sound worktree root."""
import re
HERE = "docs/process/proof-sound/"
s = open(HERE + "review-scratch/Revision2.lean").read()
head = "import Linear\n\nset_option autoImplicit false\n"
assert s.startswith(head)
s = s[len(head):]
# drop foldr_induction (doc comment through the end of its proof)
a = s.index("/-- A `foldr` over an expression keeps every invariant")
b = s.index("/-! ## The sign-normalised objective -/")
foldr = s[a:b]
s = s[:a] + s[b:]
# drop the reviewer's consumer examples and axiom lines at the end
c = s.index("/-! # The consumer the weaker hypothesis is for")
s = s[:c]
open(HERE + "impl-review-scratch/foldr_induction.agreed.txt", "w").write(foldr)
new_head = """import Lean
import Linear.Simplex.SpecTermination
import Linear.Simplex.Proofs.PhaseOne
import Linear.Simplex.Proofs.Preprocess

set_option autoImplicit false
"""
tail = """
open Lean Elab Command Meta in
elab "#dump_local_types" : command => do
  let env ← getEnv
  let names := (env.constants.map₂.toList.map (·.1)).toArray.qsort
    (fun x y => x.toString < y.toString)
  let mut dump := ""
  for n in names do
    if n.isInternalDetail then continue
    let some ci := env.find? n | continue
    unless ci matches .thmInfo _ do continue
    let ty ← liftTermElabM <| ppExpr ci.type
    dump := dump ++ s!"TYPE {n} #{ci.type.hash} levels {ci.levelParams}\\n{ty}\\n"
  logInfo dump

open Linear.Simplex in
#dump_local_types
"""
open(HERE + "impl-review-scratch/Agreed.lean", "w").write(new_head + s + tail)
print("Agreed.lean written")
