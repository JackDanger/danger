# wip/unwind: integration build triage

Built: wip/integration aaea20c9a plus fixes, dev compiler from dev/seed.sh.

## Open

None found in stages 1–3. Stage 3's proofs did not run: `checked_logic` stops at a wip/dialect proof error.

## Fixed on wip/integration (mechanical, stage 1, fast loop)

- **`compiler/interpreter/src/unwinding.rt:86`, `error: this attribute can't go here` on `#[derive(Drop)]`.**
  - d29a6127f put `AT_THE_ROOT` and `PANIC_IN_MAIN` between `Panic`'s doc, derive and struct.
  - Fix acd4c6d5c.
- **`compiler/elaborate/src/walk/calls.rt:158`, ``error: expected `&Context`, found `Context` `` in `may_be_empty(self.cx, ..)`.**
  - From 453d96653.
  - Fix f15f38596.
- **`compiler/driver/src/unwind_facts.rt:73,108`, `unwind_facts/sites.rt:51,61,63,216,228,230,326`, `unwinds_goal.rt:52,58`: 14 errors.**
  - The errors: ``error: `HashMap<ItemId, Vec<Site, Global>, FoldState>` doesn't implement `Drop`, since `Site` doesn't implement `Drop` `` and `error: a value that can't be dropped is lost here`.
  - From 252f06840 and 4f6d180eb.
  - Fix 11145f854 derives Drop for `Site`, `Target`, `Flow`, `Writer` and `Miss`.
