# Working on Danger

- **Unsure whether part of the language works? Prove it, don't argue it** (per Jack, 2026-12-19).
  - Write a proof in a proof language and run it.
  - Proofs live in `proofs/` (see its README); cite them from the design documents.
  - A claim that rests on outside behavior, such as what LLVM emits or what hardware does, gets
    the outside fact checked by running the tool, and the consequence proved.
- **Every example states its expected verdicts in `expect` lines.** `scripts/verify.sh` checks
  them in both atomicity modes.
- **A release binary's run-time speed is never traded away** (per Jack, 2026-12-20). Compromise a
  little on anything else, including compile-time and proof guarantees, before a release build
  runs slower than `rustc -O` on the same program. Keep every guarantee that costs the release
  binary nothing.
