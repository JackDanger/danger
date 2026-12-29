# ARM64 Machine-Code Model (`arm64-model`)

Formally verified AArch64 ISA, 32-bit instruction codec, and MIR-to-ARM64 refinement proofs in AnTT (0 axioms, 0 holes), mirroring `rattle/x86-model/` for Apple Silicon (`arm64-macos`) and Linux (`aarch64-linux`).

## Proof Modules (checked by `proofs/check.sh`)

| Module | Declarations | What It Proves |
|---|---:|---|
| [`proofs/src/Arm64Model.antt`](../../proofs/src/Arm64Model.antt) | 82 | 64-bit register file (`X0..X30`, `XZR`, `SP`), `PC`, `NZCV`, byte-addressed memory, Darwin/Linux `SVC` syscalls, all 14 `Cond` codes (`cond_invert_involutive`, `eval_cond_invert`), AAPCS64 callee-saved partition (`TLS=X26`, `BASE=X27`, `LIMIT=X28`, `FP=X29`, `LR=X30`), small-step/multi-step operational semantics, and composition with `ArmDependencies.antt`. |
| [`proofs/src/Arm64Codec.antt`](../../proofs/src/Arm64Codec.antt) | 59 | Exact 32-bit little-endian AArch64 encoder matching `rattle/compiler/backend/arm64/src/arm64.rt`, hierarchical decoder, `encode_lt_u32` (all 38 instructions `< 2^32`), universal round-trip soundness (`decode (encode inst) ≡ some inst`), and 24 bit-exact golden-vector proofs by `refl`. |
| [`proofs/src/Arm64Refinement.antt`](../../proofs/src/Arm64Refinement.antt) | 22 | Forward simulation `Simulates` from verified Rattle MIR (`MirStmt`, `mir_step`, `mir_run`) to `Arm64Model` (`step`, `run_steps`), `step_refinement` (all 18 statement forms), `trace_refinement`, `word_step_refinement` (32-bit encoded words), and `contract_to_arm64_sound` composing with `ContractElision.antt`. |

## Verification

```sh
# 1. Verify all AnTT proofs (0 rejected, 0 axioms, 0 holes):
ANTT=/Users/jackdanger/www/danger/rattle/antt/target/release/antt bash proofs/check.sh

# 2. End-to-end native Apple Silicon ARM64 build, execution, and AnTT byte certificate check:
python3 rattle/arm64-model/verify_arm64_verdict.py
```
