# wip/dispatch: integration build triage

Built: wip/integration aaea20c9a plus fixes, dev compiler from dev/seed.sh.

## Open

1. **Stage 2, `//compiler/typeck/tests:cases_test`, shared with wip/reach (see wip-reach.md #2).**
   - `library/core/src/arch/aarch64.rt:20` is `#![dialect(Rust)]` (59cb37a14).
   - The typeck test's crate loader does not run the Rust-dialect erasure on it.
