# Handoff: resuming the Danger build-out

Work stopped on 2026-12-21 at Jack's request. No agent is running. Every change is committed
and pushed. Start here, then read `CONTRIBUTING.md` ("Write first, build later", "Keep the work fast").

## Goal

Make Danger provably more powerful than Rust and Rattle, implemented fully with two back ends:
Rattle O3 for fast iteration and LLVM for top release speed on x86-64 and arm64. Release
run-time speed is never traded away.

## Working mode

Write the whole change by reading code, without building it. Commit it to a `wip/<topic>` branch on
the fork, JackDanger/danger-rattle (remote `fork`), and never push to `fork danger`.
`wip/integration` merges every `wip/*` branch, and one integration build runs over it.
Fix mechanical compile errors on `wip/integration` itself, naming the owning branch in the commit.
Send errors that change a proof statement, a design or a semantics back to the owning branch.

## Branch heads on `fork`

| Branch | Head | State |
|---|---|---|
| `wip/integration` | `93992259c` | Contains `simd`, `reach`, `mapping`, `dispatch`, `aarch64-verdict` and `llvm-hosted` at their heads, plus mechanical build fixes and `dev/seed.sh`. Merge the newer heads of `dialect`, `weak-adequacy`, `inbounds`, `explorer-scale` and `command` first. |
| `wip/mir-llvm-speed` | `63c009b99` | LLVM back end: speed, the AArch64 system-call shims, `FENCE_BY_SWAP`. |
| `wip/llvm-simd` | `bea45fefc` | LLVM SIMD, plus the reader fixes (const-generic immediates, cross-architecture feature names, `rattle_getauxval`). |
| `wip/llvm-hosted` | `6100a20e8` | Hosted runtime mode and `extern "Rust"` linking for an ARM-hosted compiler. |
| `wip/aarch64-verdict` | `45470b517` | AArch64 verdicts: 41 system calls converted in the runtime, a 4 KiB page check at startup. |
| `wip/dispatch` | `202e44db6` | CPU dispatch, AArch64 intrinsics, baseline features always on. |
| `wip/simd` | `f45d2aa94` | Carry-less multiply, with every proof written and no holes; goal-field names are unverified. |
| `wip/inbounds` | `53c6dabce` | Verdict-carrying builds. `steps_of = []` is the sound interim. |
| `wip/weak-logic` / `wip/weak-rows` / `wip/weak-step` | `156eca746` / `6e17b7301` / `71ac27532` | Relaxed `Weak` machine: home-naming fence atoms, fence rows, theorem 2 (`StepsMatched`). |
| `wip/weak-adequacy` | `acfc816c5` | Theorem 3 (safety over `Weak`), `never_faults` written; hypotheses still open. |
| `wip/explorer-scale` | `103a1a0a6` | Explorer fix: `History::prune` now prunes. |
| `wip/dialect` | `7619855ca` | `union`, `repr(packed)`, `repr(C)` enums: front end and proofs, with holes. |
| `wip/reach` / `wip/mapping` / `wip/command` | `4c7279140` / `8efd60656` / `0a0e1d7d3` | Rust std reach: safe `map_file`, a real `Command`. |
| `wip/unwind`, `wip/lowering`, `wip/explorer`, `wip/cargo` | `a609fa790`, `7c2f3210d`, `9683ef1b9`, `979fd8498` | Done as written. |
| `rescue/weak-checker`, `rescue/inodes` | `acfc816c5`, `0690e6867` | Unfinished edits saved at the stop; continue from them. |
| `rescue/imm`, `rescue/dispatch-abandoned` | `9f4910484`, `de3ecfc3a` | Superseded; kept only so nothing is lost. |

Danger itself is on `origin`: `main` (`3dd4fb8`), plus `wip/cargo` (hygiene, `corpus.sh --cargo`) and `wip/adopters`
(packaging, AArch64-host design, host names removed). gzippy's port is on JackDanger/gzippy branch `danger`.

## Integration build state

The build runs on CT 222 on `diligence` (see that host's `~/BUILDING.md`). Triage for each branch is in `triage/`.

1. **Fast loop:** passes after the fixes. The trusted stage 0 cannot compile the new core, so start with `dev/seed.sh` (29 s).
   - **Open:** a type error with an unsized `Mapping` `Deref`.
   - **Open:** O3 has no MapFile/AdviseFile lowering, so std at `-O3` hits SIGILL in `to_mid`.
   - **Open:** an orphan `GlobalAlloc` impl in std. Follow rustc and implement it for `System`.
2. **Front-end tests:** 6 of 7 pass. `cases_test`'s loader must erase the attributes of `#![dialect(Rust)]` modules.
3. **Proofs:** blocked on the old dialect commit. Rerun them on a head that contains `wip/dialect` `7619855ca`.
4. **Stages 4–8 have not run:** back-end proofs, trusted bootstrap, mir-llvm tests, `differential.sh`, and Danger's `verify.sh`/`separation.sh`/`fork-model.sh`/`fork-native.sh`.

## Open work, by branch

- **`wip/weak-adequacy`:**
  - `fences_measured` is false as stated, because fence rows take the caller's `asked.needs`. Restate it.
  - Prove `sealed` for core. Inlining is probably not needed.
  - Expose `weak_setting` through `contracts/src/Link.antt`.
  - Prove `fence_pre`/`fence_entry`/`fence_meets`. They need `S.home ≡ t.home`, a `home_of me h` fact, and a fact that fence bodies do nothing.
  - Write the `relaxed_released`/`relaxed_latest` steps.
  - Finish the relaxed-triple checker mode from `rescue/weak-checker`.
- **`wip/inbounds`:** close `?staged_keeps_steps`.
  - Prove `each_spec`, excluding foreign rows (`are_absent`) and runtime and launch rows (`no_specs`), and feed it with `closed_verified` to `keeps_steps`.
  - Transport the result per input, as `correct_with` does.
  - Then revert `steps_of = []`.
- **`wip/dialect`:**
  - Fill the holes `?folds_no_union`, `?packed_or_union` and `?no_unions`.
  - Unfinished callers: quick-specialize, statics, sep and the library proofs.
  - "No folded construct is a union" needs a premise on `RunsTo`.
  - `PacksSuit` is false for `packed(1) {u8, NonNull}`; hide a packed field's niche.
  - The interpreter needs to build unions from raw bytes.
  - Needs Jack's sign-off: `type_id_of` uses built-in ids for never and tuples, and the bootstrap compiler refuses to build a union value.
- **`wip/explorer-scale`:**
  - Peterson went from 1,720,131 states unfinished to 1,706 states in 1.28 s.
  - Epoch `lag_one`: 191,806 to 40,539 states.
  - Rows still running at the stop: epoch none, termination, mpmc, paxos.
  - Speed is still about 700–1,300 states/s. Find and fix the per-state cost, then rerun the 11-row table against the prototype.
- **`wip/mapping`:** finish the mapped-inode set from `rescue/inodes`, the last item being the `cp` claim.
- **`wip/command`:** `Stdio` from a file or a child's stream, and running `/bin/sh` on `ENOEXEC`.
- **After a green integration build:**
  - bisect the mir-llvm regressions (`alias_kernel` +5%, `word_frequency` +11%);
  - measure gzippy, `bench/` and the SIMD kernels against `rustc -O` on x86-64 and arm64 under qemu.

## Questions for Jack

- The name collides with danger.systems.
- Confirm the license: Cargo.toml says Apache-2.0.
- How to mark the fork's modified files that carry Anthropic's header.
- When to sign and publish.
- Whether to prototype futex parking in place of gzippy's spin-yield writer loop.
- Whether to use the idle patience node for a build container.
- Whether to rent a real ARM64 machine. That is a purchase and needs his explicit consent.
