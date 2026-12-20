# SIMD on both back ends

How vector code compiles, and is proved, on Rattle's verified back end and on the LLVM back end;
what gzippy's hot spots still need; and the order in which to build it. Paths are in the fork
(`github.com/JackDanger/danger-rattle`, branch `danger`) under `rattle/` unless they start with
`docs/`, `bench/` or `proofs/`.

## What Rattle already has

Rattle has portable SIMD end to end. Build on it; do not add a second vector type or a second
set of vector operations.

| Layer | What is there | Where |
|---|---|---|
| MIR types | `Simd(lane, count)` and `FixedSimd(lane, count)`: a vector of scalar lanes | `compiler/mir/src/ty.rt` |
| MIR operations | `Statement::Vector(local, VectorOp)`: `EachLane` (any scalar `Rvalue` per lane), `AllOnesIf` (a comparison per lane), `LaneIndices`, `Select` by a mask, `Fold`, `GetLane`, `SetLane`, `Shuffle` (constant indices), `ShuffleBy`, `Swizzle` (optionally in blocks), `ToBools`, `ToBitmask`, `FromArray`, `ToArray`, `Reinterpret`, `MaskedLoad`, `Gather`, `MaskedStore`, `Scatter`, two SHA-256 steps | `compiler/mir/src/rvalue.rt` |
| Carry-less product | `BinaryOp::CarrylessMul` and `WideOp::WideningCarrylessMul`, at any integer width and in lanes through `EachLane` | `compiler/mir/src/operator.rt` |
| Semantics | Each vector operation is a list of scalar actions, one per lane, so a lane's meaning is the scalar operator's. A swizzle index past its table gives 0; `ToBitmask` takes each lane's top bit | `logic/semantics/denotation/src/Vectors.antt` |
| Source | `core::simd`: `Simd<T, N>`, masks, the arithmetic, comparison, bit and shift traits, reductions, shuffles, `swizzle_dyn`, gathers and scatters. Each operation is a `core::intrinsics` call that `compiler/lower` turns into one `VectorOp` | `library/core/src/simd/`, `library/core/src/intrinsics.rt` (`on_lanes!`), `compiler/lower/src/emitter/vectors.rt`, `compiler/lower/specs/Lang.antt` |
| Baseline and dev code | Every `VectorOp` compiles, lane by lane where no instruction fits | `compiler/backend/codegen/baseline/src/vector/`, `codegen/quick` |
| O3 code | `VectorOp`s lower to Mid's vector operations and are selected as SSE, AVX and AVX2 instructions: `padd`, `pcmpeq`, `pmovmskb`, `pshufb`, `vpbroadcast`, `vpermq`, `vpblendvb`, blends, widening, packing and FMA. A 16-byte swizzle becomes one `pshufb` | `codegen/optimizing/lowering/src/vector/`, `codegen/optimizing/x86/select/src/vectors/`, `x86/inst/src/vector.rt` |
| Loop vectorizer | O3 runs one-block counted loops as lanes behind run-time overlap and range tests, keeping the scalar loop for the rest | `codegen/optimizing/passes/vector/README.md` |
| Proofs | O3's theorem covers all of it: `compile` gives code that does what the MIR does, on the x86 model with x86-64-v3's features | `codegen/optimizing/README.md`, `codegen/common/interface/` |
| Processor | x86-64-v3 always (`x86/inst/specs/Level.antt`). A verdict may ask for `--processor x86-64-v4+vbmi2+vnni+vpopcntdq` | `compiler/cli/src/arguments.rt`, `docs/THREAT_MODEL_DETAILS.md` |
| LLVM | `tools/mir-llvm` compiles every `VectorOp` lane by lane as scalar code | `tools/mir-llvm/src/emit.rs` (`fn vector`) |

What O3 leaves to the baseline generator, for the whole function that contains it
(`codegen/optimizing/README.md`): carry-less products, masked and scattered accesses,
`ShuffleBy`, vectors of `bool`s or pointers, over 64 lanes or a generic count, intrinsics inside
`EachLane`, and SHA-256. `passes/optimize/src/heuristics/vectors.rt` keeps such work from being
inlined into a caller, so only the function that holds it loses O3's code.

## What gzippy needs

| Hot spot | Its code | What stops Rattle O3 | What stops LLVM |
|---|---|---|---|
| CRC-32 | `decompress/parallel/crc32.rs`: `_mm_clmulepi64_si128`, `_mm_xor_si128`, `_mm_srli_si128`, `_mm_extract_epi32`, `_mm_loadu_si128`, under `#[target_feature(enable = "pclmulqdq,…")]`; the 256-bit path adds `vpclmulqdq` | No `core::arch`; no source reaches `CarrylessMul`; O3 declines `CarrylessMul`; x86-64-v3 has no `pclmulqdq` | No `core::arch`; a carry-less product is a runtime call |
| `memchr`, `memmem` | `memchr`'s x86 path: `_mm_loadu_si128`, `_mm_cmpeq_epi8`, `_mm_movemask_epi8`, `_mm_or_si128`, AVX2 forms | No `core::arch`, and `union` ([rust-reach.md](rust-reach.md), step 6) | The same |
| `matchfinder_rebase` | A branchless `iter_mut()` loop over `i16` | Nothing in the source; whether the loop vectorizer takes it is measured below | `nonnull` on the slice iterator ([gzippy-port.md](gzippy-port.md)) |
| Loads, shuffles, stores | `_mm_shuffle_epi8`, `_mm256_*` in the match copier and marker narrowing | No `core::arch` | No `core::arch` |

So the missing pieces are a source route to the carry-less product, bodies for `core::arch`'s
intrinsics, and `pclmulqdq` in O3. The vector type, its semantics and its scalar lowering exist.

## Design

### MIR: unchanged

MIR keeps its types and operations. `CarrylessMul` and `WideningCarrylessMul` are the carry-less
multiply as its own operation; in lanes it is `EachLane(Binary(CarrylessMul, ..))`. Their meaning
is already lane-wise from the scalar one, so every proof about a vector reduces to the scalar
operator's. A new MIR operation would change the interpreter, both verified generators, their
refinement proofs and mir-llvm's decoder for no gain.

### Source: the carry-less product

`compiler/lower` maps three new intrinsic names, and `core` declares them:

| `core::intrinsics` | MIR |
|---|---|
| `carryless_mul<T>(a: T, b: T) -> T` | `Binary(CarrylessMul, T, a, b)` |
| `widening_carryless_mul<T>(a: T, b: T) -> (T, T)` | `Intrinsic(Wide(WideningCarrylessMul, (T, T)), [a, b])`, in the field order MIR's `Wide` gives |
| `simd_carryless_mul<T, N>(a, b) -> Simd<T, N>` | `Vector(EachLane(Binary(CarrylessMul, T, a, b)))` |

Each is a row in `Lang.antt`'s intrinsic table and an arm in `vectors.rt` or the scalar
intrinsic emitter, proved against the table as the other rows are. `core::num` gives the unsigned
integers `carryless_mul` and `widening_carryless_mul` methods, and `core::simd` gives
`Simd<u{8,16,32,64}, N>` `carryless_mul`. Rust has no stable name for these, so the names follow
MIR's.

### Source: `core::arch` bodies

The Rust-reach agent owns `core::arch::x86_64`: the types (`__m128i` is `[u8; 16]` aligned to 16,
`__m256i` is `[u8; 32]` aligned to 32), each intrinsic's Rust signature, `#[target_feature]` and
`MIR.features`, and detection. This design supplies each intrinsic's **body**, written with
`core::intrinsics`' vector operations on `Simd` views of those bytes, so that:

- Rattle's back ends compile every intrinsic, and a verdict covers a program that calls one;
- its specification is its MIR, whose meaning reduces lane by lane to the scalar operators;
- mir-llvm may still replace a call by the LLVM intrinsic in the README's table, which is then a
  claim that the LLVM intrinsic computes what the body computes, checked by the differential tests.

Each body is `#[inline(always)]`. A body converts with `transmute` (`Intrinsic::Transmute`, which
costs O3 nothing) to the lane type, does one or two vector operations, and converts back.
Immediates are `i32` arguments, so a body handles every value of one and is folded when it is a
constant after inlining.

| Intrinsic | Body |
|---|---|
| `_mm_loadu_si128`, `_mm_storeu_si128`, `_mm256_loadu_si256`, `_mm256_storeu_si256` | `load_unaligned`, `store_unaligned` of the `__m*` type. Contract: as `ptr::read_unaligned` and `ptr::write_unaligned` of that many bytes |
| `_mm_load_si128`, `_mm_store_si128` | `load`, `store`. Contract: as `ptr::read` and `ptr::write`, which ask for alignment 16 |
| `_mm_setzero_si128`, `_mm_set1_epi8/16/32/64x`, `_mm_set_epi*`, `_mm_setr_epi*` | `simd_from_array` of the lanes, highest first for `set`; `simd_splat` |
| `_mm_and_si128`, `_mm_or_si128`, `_mm_xor_si128`, `_mm_andnot_si128` | `simd_and`, `simd_or`, `simd_xor` on `u64x2`; `andnot` is `simd_and(simd_not(a), b)` |
| `_mm_add_epi8/16/32/64`, `_mm_sub_epi*` | `simd_wrapping_add`, `simd_wrapping_sub` on `u8x16`, `u16x8`, `u32x4`, `u64x2` |
| `_mm_min_epu8`, `_mm_max_epu8` | `simd_min`, `simd_max` on `u8x16` |
| `_mm_cmpeq_epi8/16/32/64` | `simd_eq::<uK, iK>`: all ones where equal |
| `_mm_movemask_epi8`, `_mm256_movemask_epi8` | `simd_to_bitmask` of `i8x16` or `i8x32`, which takes each lane's top bit, as `pmovmskb` does |
| `_mm_shuffle_epi8` | `simd_swizzle` in blocks of 16 on `u8x16`, by `indices & 0x8f`: a set top bit sends the index past the table, which gives 0, as `pshufb` does |
| `_mm_slli_si128::<N>`, `_mm_srli_si128::<N>` | `simd_swizzle` of the bytes by `lane_indices ∓ N`, with indices past 15 giving 0; `N` above 15 gives zero |
| `_mm_slli_epi16/32/64`, `_mm_srli_epi*` | `simd_shl`, `simd_shr` by the count when it is below the lane width, and zero otherwise, since x86 clears where MIR's wrapping shift reduces the count |
| `_mm_extract_epi32::<N>`, `_mm_cvtsi128_si32/64` | `GetLane` of `u32x4` at `N & 3`, or of lane 0 |
| `_mm_clmulepi64_si128::<IMM>` | `widening_carryless_mul` of lane `IMM & 1` of `a` and lane `(IMM >> 4) & 1` of `b`, as a `u64x2` of the low and high halves |
| `_mm256_*` of the above | The same on 32-byte types. `_mm256_shuffle_epi8` and the byte shifts work in each 16-byte half, so their swizzles use blocks of 16 |
| `_mm256_clmulepi64_epi128` (`vpclmulqdq`) | Two `_mm_clmulepi64_si128` bodies, one per half |

The safe intrinsics need no contract: a body is total lane arithmetic, and MIR's operations
define every lane. The loads and stores carry the contracts in the table. `core`'s build keeps
listing the module's detection part (`__cpuid`, `_xgetbv`) as unproved, and the bodies outside it
are proved with the rest of `core`.

### Detection

Rattle's back ends emit x86-64-v3 instructions in every function, and their theorem assumes the
processor has them. Detection of a feature in the build's level can therefore answer true as a
constant on both back ends, with no `cpuid`: a processor without it cannot run the program at all.
`std::arch::detect` answers:

| Feature | Rattle's back ends | LLVM |
|---|---|---|
| In x86-64-v3: `sse2` to `sse4.2`, `ssse3`, `popcnt`, `avx`, `avx2`, `bmi1`, `bmi2`, `lzcnt`, `fma`; `pclmulqdq` once M2 adds it to the level | true, a constant | true, a constant, when the build's `--target-cpu` has the feature |
| Above it: `vpclmulqdq`, `avx512*` | false, a constant, unless the verdict's `--processor` has it | `cpuid` and `xgetbv`, unless `--target-cpu` has it |

A constant answer lets O3 and LLVM drop the fallback path. A function reached with a feature
above the level still computes the right answer on Rattle's back ends, since its intrinsics
have portable bodies; it is only slower.

`#[target_feature]` changes nothing on Rattle's back ends: their code is for the level whatever
the attribute says. mir-llvm reads `MIR.features` and gives the function `"target-features"`.

### Rattle's back end, in stages

1. **Lane by lane, everywhere (exists).** Every `VectorOp` compiles with the baseline and dev
   generators, and most at O3 as SSE and AVX2. The new intrinsics add no MIR, so they compile on
   every generator the day they lower, and the backend's theorem covers them unchanged.
   `CarrylessMul` runs on the baseline generator, in the function that holds it.
2. **`pclmulqdq` at O3.** The x86 model already defines `pclmulqdq`
   (`x86-model/x86/antt/X86/Insn/Simd/Crypto.antt`) and its CPUID bit (`Config/Feature.antt`).
   - `x86/inst`: `PackedOp::Pclmulqdq { imm }` (or its own `Op`), its encoding (`66 0F 3A 44 /r
     ib`, VEX `vpclmulqdq` on 128 bits), its proof against the model's decoder, and `Needs`
     gains `Feature.pclmulqdq`.
   - `Level.antt` gains `pclmulqdq`. The model covers Intel from Haswell, Gracemont for small
     cores, and AMD from Zen, and every one of them has it, so the stated processor does not
     narrow. `in_version_3` stays true for every feature in the list.
   - Mid gains a carry-less product of two words into two words, with its meaning in
     `codegen/common/words/` from `CarrylessMul`'s; lowering maps `CarrylessMul` and
     `WideningCarrylessMul` at 64 bits or less (narrower widths zero-extended) and
     `EachLane(CarrylessMul)` on `u64x2` to it instead of declining; selection picks
     `pclmulqdq` with the halves in `imm`.
   - `heuristics/vectors.rt` and `cost.rt` stop treating carry-less work as rare, so an inlined
     `_mm_clmulepi64_si128` keeps its caller in O3.
3. **What the `core::arch` bodies reach.** Build each differential program with `--notes`, which
   names every function O3 hands to the baseline generator and why. Give O3 each operation that a
   gzippy kernel hands over, smallest first. `ShuffleBy` is the likely one: the byte shifts use a
   swizzle by an index vector that is constant after inlining, which O3 already takes as
   `pshufb`, but any that stays unknown falls back.
4. **`vpclmulqdq` under `--processor`.** As the AVX-512 processor does: a second level that a
   verdict names, never the default, since Haswell and Zen 1 and 2 lack it.

**AArch64 has no verified back end.** NEON comes only through LLVM, by the mapping below. A
verified AArch64 generator is its own project, larger than all of this.

### LLVM: what each operation lowers to

mir-llvm lowers by MIR operation, so a `core::arch` body, a `core::simd` call and a loop the
library vectorized by hand all reach the same instructions. For `Simd<T, N>` the LLVM type is
`<N x iK>` (or `<N x float>`, `<N x double>`), and the in-memory layout is unchanged.

| MIR | LLVM IR |
|---|---|
| `EachLane(Binary(Add/Sub/Mul, wrapping))`, bit operations | `add`, `sub`, `mul`, `and`, `or`, `xor` on vectors |
| `EachLane(Binary(Add/Sub, saturating))` | `llvm.uadd.sat`, `llvm.sadd.sat`, `llvm.usub.sat`, `llvm.ssub.sat` |
| `EachLane(Binary(Shl/Shr, wrapping))` | `shl`, `lshr` or `ashr` by `count & (width - 1)` |
| `EachLane(Binary(Min/Max))` on integers | `llvm.umin`, `llvm.smin`, `llvm.umax`, `llvm.smax` |
| `EachLane(Binary(CarrylessMul))` on `u64` | per lane, `llvm.x86.pclmulqdq` in a function whose features have `pclmulqdq`, and `llvm.aarch64.neon.pmull64` with `aes` on AArch64; otherwise the runtime function |
| `EachLane(Unary(Not))`, `Neg` | `xor` with all ones, `sub` from zero |
| `AllOnesIf(Eq/Ne/Lt/…)` | `icmp` or `fcmp`, then `sext` to the lane type |
| `Select(TrueLanes(m), a, b)` | `icmp ne m, 0`, then `select` |
| `Select(TopBits(m), a, b)` | `icmp slt m, 0`, then `select` |
| `Select(SetBits(bits), a, b)` | `bitcast` of `bits` truncated to `iN` to `<N x i1>`, then `select` |
| `Fold(Add/Mul/And/Or/Xor/Min/Max, start, v)` | `llvm.vector.reduce.*` of `v`, then the scalar operator with `start` |
| `GetLane`, `SetLane` | `extractelement`, `insertelement` |
| `LaneIndices` | a constant vector `<0, 1, …>` |
| `Shuffle(a, b, indices)` | `shufflevector` |
| `Swizzle(Some(16), table, idx)` on `u8x16`/`u8x32` | `llvm.x86.ssse3.pshuf.b.128` or `llvm.x86.avx2.pshuf.b` of `table` and `idx` with any index of 16 or more sent to 128, and on AArch64 `llvm.aarch64.neon.tbl1` |
| `Swizzle(None, …)`, `ShuffleBy` | `extractelement` per lane, with the out-of-range test; LLVM folds it when the indices are constant |
| `ToBitmask(v)` | `icmp slt v, 0`, `bitcast` `<N x i1>` to `iN`, `zext` to `i64` |
| `ToBools`, `FromArray`, `ToArray`, `Reinterpret` | `icmp`, `load`/`store` through the same memory, `bitcast` |
| `MaskedLoad`, `MaskedStore`, `Gather`, `Scatter` | `llvm.masked.load`, `llvm.masked.store`, `llvm.masked.gather`, `llvm.masked.scatter`, with the alignment MIR gives |
| `Sha256Rounds`, `Sha256Schedule` | the runtime functions, as now |

Each row is checked by `ops_test.sh`, which runs every construct under the interpreter and
LLVM on both targets, and by the differential programs below. mir-llvm emits these by operation,
never by a function's path, so no row trusts a name.

### Tests

Each program is in `tools/mir-llvm/tests/programs/` and runs on rustc, Rattle dev, Rattle O3, the
interpreter and LLVM on both targets, with identical output (`differential.sh`, both lanes).

| Program | What it checks |
|---|---|
| `carryless.rs` | `carryless_mul` and `widening_carryless_mul` at every width and in `u64x2`, against a shift-and-xor loop, on edge values (0, 1, all ones, top bit only) |
| `crc32_clmul.rs` | A CRC-32 by `_mm_clmulepi64_si128` folding, as gzippy's, against a table CRC-32, on lengths 0 to 4,096 |
| `memchr_sse2.rs` | `memchr` by `_mm_cmpeq_epi8` and `_mm_movemask_epi8` over 16-byte blocks, against `iter().position`, at every alignment and needle position |
| `arch_lanes.rs` | Every `core::arch` body in the table on edge inputs: shift counts 0, width − 1, width, 255; shuffle indices with the top bit set; `set` against `setr` order |

A program that uses `core::arch` builds with rustc's stable toolchain, which is the oracle. Until
`core::arch` lands, the `carryless.rs` program uses `core::simd`, and rustc builds it with
`nightly-2026-08-15` under `#![feature(portable_simd)]` and a shift-and-xor `carryless_mul`.

## What it costs the upstream-identical claim

[power.md](power.md) says `compiler/backend` is byte for byte upstream's. It already differs by
one line: `runtime/src/calls.rt` gained `sched_setaffinity` (fork commit `f69a3b100`).

- **M1 and the `core::arch` bodies change no file under `compiler/backend`.** They change
  `compiler/lower`, `library/core` and `library/std`, which the fork already changes.
- **M2 changes `compiler/backend`:** `x86/inst`, `x86/encode`, the Mid IR, lowering, selection,
  emission, `Level.antt` and `Needs.antt`, and their proofs.
- **What is lost** is the shortcut, not the guarantee. The backend's theorem is re-proved on every
  bootstrap and Bazel run, so a changed backend has the same theorem as upstream's. What goes:
  - upstream's back-end fixes no longer merge without conflict in the files M2 touches. Upstream is
    a research preview with no maintenance promised, so the expected cost is small;
  - the F0 CI job that fails on any difference from upstream becomes a check against a listed set
    of fork changes;
  - [power.md](power.md)'s row "No guarantee lost … byte-identical" becomes "re-proved".
- **What is kept:** every release binary that uses no carry-less product is unchanged byte for
  byte, which `scripts/unchanged.sh` checks before each push.

## Milestones

Days are agent-days with the fast loop, as in [rust-reach.md](rust-reach.md). All are estimates.

| Milestone | Work | Proof work | Days (estimate) |
|---|---|---|---|
| M1: carry-less product from source | The three intrinsics in `compiler/lower` and `core`, the methods, `carryless.rs` | `Lang.antt` rows and the lowering's existing proof extended; `core`'s methods proved like the other integer methods | 2 |
| M1b: `core::arch` bodies | The table above, once the Rust-reach agent's declarations land; `arch_lanes.rs`, `crc32_clmul.rs`, `memchr_sse2.rs`; detection by level | Contracts for the loads and stores; the bodies proved with `core` | 4 |
| M2: `pclmulqdq` at O3 | Instruction, encoding, level, Mid operation, lowering, selection, heuristics | The encoding against the model's decoder; the Mid operation's meaning against `CarrylessMul`'s; the lowering and selection rules, as for `pmuludq` | 8 |
| M3: O3 coverage for gzippy's kernels | Whatever `--notes` shows falls back, starting with `ShuffleBy` by a known index vector | One lowering rule and its proof each | 2–6 |
| M4: `vpclmulqdq` under `--processor` | A second level and the 256-bit form | As M2, for one more encoding | 3 |
| LLVM vectors | The table above in `tools/mir-llvm` (the LLVM agent) | None: trusted, and checked by `ops_test.sh` and the differential programs | 5 ([rust-reach.md](rust-reach.md), step 5) |

## Measurements

[to be filled from the runs below]
