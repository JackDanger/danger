# wip/mapping: integration build triage

Built: wip/integration aaea20c9a plus fixes, dev compiler from dev/seed.sh. All open items come from 62ae9e431.

## Open

1. **Stage 1 (fast loop, std), `library/std/src/fs/mapping/unproved.rt:121`.**
   - Error: `error: this has no size, so it has to be behind a reference, or in a type such as 'Box'` on `type Target = [u8];`.
   - Rattle's `Deref` takes no unsized `Target`.
   - Built past it by deleting the `Deref` impl in a host-only patch.
2. **Stages 2 and 3, O3 object step of `//library/std:std`: the dev compiler dies with SIGILL.**
   - `gdb` shows `_panic` from `to_mid::intrinsic::atomic::operate`.
   - `compiler/backend/codegen/optimizing/lowering/src/intrinsic.rt:117` sends every unlisted intrinsic to `on_words`, and from there to `atomic::operate`'s `_ => unreachable!()`.
   - `MapFile` and `AdviseFile` have no O3 lowering. `is_routine` and `routine::operate` don't list them, though the baseline and `cost.rt` do.
   - Failing step: `dev_rattle object --crate-name std --library-crates std --threads 8 ... -O3`.
   - Built past it with a host-only patch: `Intrinsic::MapFile | Intrinsic::AdviseFile => pass.out.declined = Some(Declined::Operator)`.

## Fixed on wip/integration (mechanical)

- **Stage 1, `library/std/src/fs/mapping/unproved.rt:25`:**
  ``error: nothing named `Debug` is in scope``.
  - Fix 10d22ce54 imports `crate::fmt::Debug`.
- **Stage 3, `logic/semantics/denotation/src/Intrinsics.antt:172`:**
  ``error: in `RattleDenotation.Intrinsics`: `offset` is a constructor here, and the left side of `←` only binds names``.
  - Fix fa42aae27 binds it as `start`.
