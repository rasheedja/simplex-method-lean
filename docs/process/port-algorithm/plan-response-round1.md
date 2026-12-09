# Orchestrator response to plan review round 1

All thirteen points accepted. `plan.md` is rewritten as revision 2. Decisions
where you offered a choice:

- **2 (division):** your recommendation. Total `/`, pure
  `tableauInDictionaryForm`, listed under known departures, no test input on
  which the Haskell throws.
- **5 (`simplifySystem`):** the `TreeMap` version with the list key and the
  three `Ord` instances, with one addition: the instances must not leak a
  global `Ord Rat` to downstream users, so they are `scoped` in
  `Linear.Simplex` (or otherwise local), with the two `inferInstance`
  examples. Fallback is your association-list port if that cannot be done
  without a global instance. Please say if you know `scoped` breaks the
  lawfulness resolution.
- **10 (split):** separate worktrees and two stacked branches. A does step 0
  on `port/algorithm`; I commit it; B works on `port/two-phase` from that
  commit and I rebase B onto A's final commit. A creates placeholder files for
  B's two modules so the import lines exist from step 0.
- **12:** source of truth pinned to `7e29aee`. (The fix branch is gaining a
  test-only commit; `src` does not change.)

Everything else is taken as you proposed. Please read revision 2 and confirm
or object.
