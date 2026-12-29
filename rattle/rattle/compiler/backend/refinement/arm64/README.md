# ARM64 Refinement (`backend/refinement/arm64`)

Mirrors [`../x86/README.md`](../x86/README.md) for Apple Silicon (`arm64-macos`) and Linux (`aarch64-linux`).

## Proof Architecture

1. **ISA & Memory Semantics** — [`proofs/src/Arm64Model.antt`](../../../../../../proofs/src/Arm64Model.antt) formalizes `Arm64State` (`X0..X30`, `XZR`, `SP`, `PC`, `NZCV`, byte-addressed memory, Darwin/Linux `SVC` syscall trace) and composes with `ArmDependencies.antt`, `Views.antt`, and `Relaxed.antt` for AArch64 weak-memory ordering (`LDAR`, `STLR`, `LDADDAL`, `SWPAL`, `CASAL`, `DMB ISH`).
2. **32-bit Encoder/Decoder Soundness** — [`proofs/src/Arm64Codec.antt`](../../../../../../proofs/src/Arm64Codec.antt) proves that the 32-bit little-endian encodings emitted by `arm64/src/arm64.rt` are bounded by `2^32` (`encode_lt_u32`) and decode back to the exact modeled `Arm64Inst` (`decode (encode inst) ≡ some inst`).
3. **MIR-to-ARM64 Simulation & Contract Composition** — [`proofs/src/Arm64Refinement.antt`](../../../../../../proofs/src/Arm64Refinement.antt) proves single-step (`step_refinement`) and multi-step (`trace_refinement`) forward simulation from verified Rattle MIR to `Arm64Model` and composes with `ContractElision.antt` (`contract_to_arm64_sound`) so proved Danger contracts carry down to the emitted 32-bit ARM64 machine-code words.
