# Commit hashes before and after the history rewrite of 2026-12-11

The commit messages carried a co-author trailer that was removed. Trees, authors, dates and
messages are otherwise unchanged. The process records under `docs/process/` cite the old hashes.

| Old | New | Subject |
|---|---|---|
| `8e7e464` | `83a5df7` | docs: add the licence and point the README at the ported commit's pull request |
| `a273f76` | `2baf551` | docs: say which Haskell code was ported and make the README example runnable |
| `71bb5e0` | `76a7030` | docs: add the README and the final branch's process record |
| `bb39426` | `18de107` | feat: state total correctness and add the solver with no fuel |
| `8bce0e0` | `7d56a6f` | docs(process): record the termination branch plan and reviews |
| `fd728b2` | `8a4573c` | feat(proofs): prove simplexPivot terminates under Bland's rule |
| `2ac8db2` | `f056424` | feat(proofs): add the general lemmas Bland's argument needs |
| `d9a5086` | `9c50860` | docs(proofs): correct what the soundness module docs say about fuel; record the review |
| `440ae9c` | `16b259e` | feat(proofs): prove the solver sound |
| `d0c1c82` | `b30bdfb` | docs(proofs): correct the PhaseOne module doc; record the phase-one review |
| `5ed5e7a` | `2fb38ae` | feat(proofs): prove phase one gives true answers |
| `966187d` | `5a3c30d` | feat(proofs): phase one, the start dictionary |
| `029a850` | `0394a9d` | feat(proofs): phase one, one constraint to one tableau row |
| `fc8d5f0` | `f9eb5c7` | feat(proofs): phase one, from the start dictionary to the verdict |
| `0a581e3` | `0bbf881` | feat(proofs): add the phase-one definitions and the lemmas they rest on |
| `bab42c3` | `6fb436f` | feat(proofs): phase one, the start dictionary |
| `9f75b9e` | `7a0c89f` | feat(proofs): phase one, one constraint to one tableau row |
| `0ad38b3` | `6a4a03a` | feat(proofs): phase one, from the start dictionary to the verdict |
| `6c62f9f` | `c523bea` | feat(proofs): add the one-step infeasible bridge lemma; record the transforms review |
| `576da6f` | `4218b44` | feat(proofs): add the phase-one definitions and the lemmas they rest on |
| `c3f0752` | `a9372b7` | feat(proofs): prove the variable transforms faithful |
| `97e9b3a` | `0b74b2d` | docs(proofs): mark internal definitions; record the simplifySystem review |
| `ede9bb4` | `64b69db` | feat(proofs): prove simplifySystem and constant-constraint handling keep the solutions |
| `10a463d` | `c749bfc` | docs(proofs): correct two module doc sentences; record the simplexPivot review |
| `f8ab57c` | `8820a35` | feat(proofs): prove simplexPivot's answers true of its dictionary |
| `a8aea84` | `e577ff1` | docs(process): record the pivot branch plan and review |
| `88e6732` | `0e3b9c3` | feat(proofs): add row sign lemmas and move generic lookups to MapLemmas |
| `172b55c` | `afa5238` | feat(proofs): give dictionaries a meaning and prove pivot preserves it |
| `11eeaba` | `6af604e` | docs(process): record the fuel branch plan and review |
| `5254641` | `e6db063` | feat(proofs): prove more fuel never changes an answer |
| `1d1d262` | `1291a1b` | docs(process): record the lemma library review rounds |
| `094c623` | `a0fe046` | feat(proofs): add sign lemmas and lookup companions from the review |
| `0af62d2` | `c0b778f` | feat(proofs): add lemmas about linear expressions and the map helpers |
| `22957bb` | `2492f47` | docs(process): record the TwoPhase port re-review |
| `cbc5b64` | `2733be2` | test(two-phase): pin removeArtificialBasics, the error sites and direct-call behaviours |
| `baa91f9` | `d648263` | feat(two-phase): port Linear.Simplex.Solver.TwoPhase |
| `205d77a` | `65b66b5` | docs(process): record the Util port review |
| `8dbfd26` | `fa2272b` | test(util): check Util and the map helpers against Haskell output |
| `55682bd` | `3a0576a` | feat(util): port Linear.Simplex.Util and the shared map helpers |
| `d78278b` | `3b46124` | docs(process): add the agreed port plan and its review record |
| `b7c436b` | `1d010fc` | docs(process): record the termination spec confirmation |
| `b6dd822` | `faf5ea3` | feat(spec): add the termination specification |
| `9093a20` | `ecffa29` | feat(spec): require optimal answers to mention only the problem's variables |
| `efd71ba` | `c919a28` | docs(process): record spec review round 1 and the response |
| `bb417a2` | `da9cd83` | docs(process): add the spec review brief |
| `d5e9210` | `8f9eb3a` | chore: set up the Lean project with mirrored types and the soundness spec |
