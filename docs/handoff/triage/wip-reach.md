# wip/reach: integration build triage

Built: wip/integration aaea20c9a plus fixes, dev compiler from dev/seed.sh.

## Open

1. **Stage 1 (fast loop, std), `library/std/src/alloc/unproved.rt:17`, from cf027158d.**
   - Error: `error: an impl has to be in the crate of its type or its trait` on `unsafe impl GlobalAlloc for Heap`.
   - `Heap` belongs to crate `heap`, and `GlobalAlloc` to core.
   - Built past it by deleting this impl, and `System`'s `GlobalAlloc` impl at :39 that calls it, in a host-only patch. That deletion produced 4 follow-on ``error: `Heap` has no method `alloc` `` errors (alloc, dealloc, alloc_zeroed, realloc).
2. **Stage 2, `//compiler/typeck/tests:cases_test` fails: `core: unknown attribute` (5 times, no position).**
   - `library/core/src/arch/x86_64.rt:18` is `#![dialect(Rust)]`, and :118 has `#[allow(non_snake_case)]`. Both come from 2956acc9b.
   - The typeck test's crate loader (`compiler/resolve/tests/loader`) parses core without the Rust-dialect erasure that drops `allow`.
   - wip/dispatch (`arch/aarch64.rt`) and wip/dialect (`inline_asm.rt`) add such modules too.
3. **Bootstrap order: the trusted stage 0 cannot compile this core.**
   - Stage 0 is `~/fastloop/trusted/rattle`, built from fork/danger 8ddc9af6a.
   - `#[target_feature]` (fb8d6d2fe; used by 2956acc9b and c9534b785) is an `unknown attribute` there: 17 errors in `library/core/src/arch/x86_64.rt` (201, 264, 463, 470, 477, 684, 732, 807, 815, 823, …, 937).
   - Handled by `dev/seed.sh` (c6f773d8b). A push to fork danger needs `./bootstrap.sh` from such a seed, or a promoted stage 0.

## Fixed on wip/integration (mechanical)

- **Stage 1, `library/std/src/process/command.rt:244,245,271`, from cf027158d:**
  ``error: no macro named `write` is in scope``.
  - Fix f2d806a06 uses `crate::write!`.
