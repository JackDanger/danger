# SIMD on both back ends

How vector code compiles, and is proved, on Rattle's verified back end and on the LLVM back end;
what gzippy's hot spots still need; and the order in which to build it. Compiler paths are relative to [`rattle/rattle/`](../rattle/rattle/).
Paths beginning with `docs/`, `proofs/`, `examples/`, `crates/` or `bench/`
are relative to the repository root.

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
| Proofs | O3's theorem covers all of it: `compile` gives code that does what the MIR does, on the x86 model with x86-64-v3's features. A proved build refuses vectors of generic lanes | `codegen/optimizing/README.md`, `codegen/common/interface/` |
| Processor | x86-64-v3 always (`x86/inst/specs/Level.antt`). `--processor x86-64-v4+…` only picks `asm fn` code in `theorem` and `verdict`; `build` refuses it and no code generator reads it | `compiler/cli/src/arguments.rt`, `compiler/prover/src/theorem.rt` |
| LLVM | `tools/mir-llvm` lowers each `VectorOp` to one LLVM vector operation by the table below, lane by lane only for `bool`, pointer or `i128` lanes and counts that are not a power of two up to 64; `core::arch` rows by `ItemId`, and `#[target_feature]` as `target-features` (fork `wip/llvm-simd`, not yet built) | `tools/mir-llvm/src/emit/lanes.rs`, `emit/arch.rs`, `features.rs` |

What O3 leaves to the baseline generator, for the whole function that contains it
(`codegen/optimizing/README.md`): carry-less products, masked and scattered accesses,
`ShuffleBy`, vectors of `bool`s or pointers, over 64 lanes or a generic count, intrinsics inside
`EachLane`, and SHA-256. The inliner keeps most of that inside its own function:
`passes/optimize/src/heuristics/cost.rt` prices a scalar `CarrylessMul` as declined, and
`heuristics/vectors.rt` does the same for rare work on vectors. Neither looks at
`Intrinsic(Wide(WideningCarrylessMul))`, so a callee that holds one is inlined, and its caller
goes to the baseline generator with it. Until M2 below, write a carry-less product as
`Binary(CarrylessMul)` at `u128` and mark the function that holds it `#[inline]`, never
`#[inline(always)]`: whether `always` overrides a declined price is not established.

## What gzippy needs

| Hot spot | Its code | What stops Rattle O3 | What stops LLVM |
|---|---|---|---|
| CRC-32 | `decompress/parallel/crc32.rs`: `_mm_clmulepi64_si128`, `_mm_xor_si128`, `_mm_srli_si128`, `_mm_extract_epi32`, `_mm_loadu_si128`, under `#[target_feature(enable = "pclmulqdq,…")]`; the 256-bit path adds `vpclmulqdq` | No `core::arch`; O3 declines `CarrylessMul`; x86-64-v3 has no `pclmulqdq` | No `core::arch`; a carry-less product is a runtime call |
| `memchr`, `memmem` | `memchr`'s x86 path: `_mm_loadu_si128`, `_mm_cmpeq_epi8`, `_mm_movemask_epi8`, `_mm_or_si128`, AVX2 forms | No `core::arch`, and `union` ([rust-reach.md](rust-reach.md), step 6) | The same |
| `matchfinder_rebase` | A branchless `iter_mut()` loop over `i16` | Nothing in the source; whether the loop vectorizer takes it is under "Measurements" | `nonnull` on the slice iterator ([gzippy-port.md](gzippy-port.md)) |
| Loads, shuffles, stores | `_mm_shuffle_epi8`, `_mm_packus_epi16`, `_mm256_permute4x64_epi64`, `_mm256_extracti128_si256`, `_mm256_castsi256_si128`, `_mm_cmpgt_epi16`, `_mm256_i32gather_epi32`, `_mm_prefetch`, `_mm256_zeroupper` and the `_pd`/`_ps` forms in `squeeze.rs` | No `core::arch`; O3 declines `Gather` | No `core::arch` |

The vector type, its semantics and its lane-by-lane lowering exist. What is missing is a source
route to the carry-less product, bodies for `core::arch`'s intrinsics, and `pclmulqdq` at O3.

## Design

### MIR: unchanged

MIR keeps its types and operations. `CarrylessMul` and `WideningCarrylessMul` are the carry-less
multiply as its own operation; in lanes it is `EachLane(Binary(CarrylessMul, ..))`. Their meaning
is already lane-wise from the scalar one, so every proof about a vector reduces to the scalar
operator's. A new MIR operation would change the interpreter, both verified generators, their
refinement proofs and mir-llvm's decoder for no gain.

### Source: the carry-less product (M1)

Rust's nightly `uint_carryless_mul` names the operations, so the dialect takes Rust's names and
signatures: `uN::carryless_mul(self, rhs: uN) -> uN` for every unsigned width, and
`uN::widening_carryless_mul(self, rhs: uN) -> u2N` up to `u64`.

| Piece | Change |
|---|---|
| `core::intrinsics` | `carryless_mul<T>(left: T, right: T) -> T`, and `simd_carryless_mul` in `on_lanes!` |
| `compiler/resolve/src/headers/intrinsic.rt` | `carryless_mul`'s signature, `[A, A, A]` |
| `compiler/lower` | `Lang.antt` rows `carryless_mul` (`it.binary Mir.carryless_mul`) and `simd_carryless_mul` (`it.each_binary`), and their arms in `emitter/operators.rt` and `emitter/vectors.rt`, which their `ensures` tie to the rows |
| `compiler/proving/proof-terms` | `carryless_mul` as a total operator, `op_carryless_mul`, scalar and in lanes |
| `logic/checker/src/Terms.antt` | exports `carryless_mul as op_carryless_mul`, the checker's word for it |
| `core::num` | the methods. `carryless_mul` calls the intrinsic; `widening_carryless_mul` is `carryless_mul` at twice the width, which is the whole product. Each `ensures` is `specs.bits.carryless_mul`, the logic's `carryless_product` |

`widening_carryless_mul` goes through `Binary(CarrylessMul)` at the wider type, never
`Wide(WideningCarrylessMul)`, so the inliner's price keeps it out of a caller until M2. `core::simd`
gets no `carryless_mul` method, since Rust's `std::simd` has none: `core::arch` bodies call
`simd_carryless_mul` directly.

### Source: `core::arch` bodies (M1b)

The Rust-reach agent owns `core::arch::x86_64`: the types (`__m128i` is `[u8; 16]` aligned to 16,
`__m256i` is `[u8; 32]` aligned to 32), each intrinsic's Rust signature, `#[target_feature]`,
`MIR.features`, `cfg(target_feature)` and detection. This design supplies each intrinsic's
**body**, written with `core::intrinsics`' vector operations on `Simd` views of those bytes, so
that Rattle's back ends compile every intrinsic, a verdict covers a program that calls one, and
its meaning reduces lane by lane to the scalar operators.

A body converts with `transmute` to the lane type, does one or two vector operations, and
converts back. An immediate is an `i32` argument: a body reads it as `imm & 0xff`, as the
instruction's 8-bit field does, and folds when it is a constant after inlining. Logical shifts
work on unsigned lanes, since MIR's `Shr` on a signed lane is arithmetic.

| Intrinsic | Body |
|---|---|
| `_mm_loadu_si128`, `_mm_storeu_si128`, `_mm256_loadu_si256`, `_mm256_storeu_si256` | `load_unaligned`, `store_unaligned` of the `__m*` type. Contract: as `ptr::read_unaligned` and `ptr::write_unaligned` of that many bytes |
| `_mm_load_si128`, `_mm_store_si128` | `load`, `store`. Contract: as `ptr::read` and `ptr::write`, which ask for alignment 16 |
| `_mm_setzero_si128`, `_mm_set1_epi8/16/32/64x`, `_mm_set_epi*`, `_mm_setr_epi*` | `simd_splat`; `simd_from_array` of the arguments, reversed for `set`, which names the highest lane first |
| `_mm_cvtsi32_si128`, `_mm_cvtsi64_si128` | `simd_from_array` with the value in lane 0 and zeros above |
| `_mm_cvtsi128_si32`, `_mm_cvtsi128_si64` | `GetLane` 0 of `u32x4` or of `u64x2` |
| `_mm_and_si128`, `_mm_or_si128`, `_mm_xor_si128`, `_mm_andnot_si128` | `simd_and`, `simd_or`, `simd_xor` on `u64x2`; `andnot(a, b)` is `simd_and(simd_not(a), b)` |
| `_mm_add_epi8/16/32/64`, `_mm_sub_epi*` | `simd_wrapping_add`, `simd_wrapping_sub` on `u8x16`, `u16x8`, `u32x4`, `u64x2` |
| `_mm_min_epu8`, `_mm_max_epu8` | `simd_min`, `simd_max` on `u8x16` |
| `_mm_cmpeq_epi8/16/32/64`, `_mm_cmpgt_epi16` | `simd_eq::<uK, iK>`, `simd_gt::<iK, iK>`: all ones where it holds |
| `_mm_movemask_epi8`, `_mm256_movemask_epi8` | `simd_to_bitmask` of `i8x16` or `i8x32`, which takes each lane's top bit with lane 0 as bit 0, as `pmovmskb` does |
| `_mm_shuffle_epi8` | `simd_swizzle` on `u8x16` by `indices & 0x8f`: a set top bit sends the index past the table, which gives 0, as `pshufb` does. With no block and a table of 16, O3 selects one `pshufb` |
| `_mm_slli_si128`, `_mm_srli_si128` | With `n = imm & 0xff`: zero when `n > 15`, else `simd_swizzle` of the bytes by `lane_indices - n` or `+ n` as `u8`, where an index past 15 gives 0 |
| `_mm_slli_epi16/32/64`, `_mm_srli_epi16/32/64` | With `n = imm & 0xff`: zero when `n` is at least the lane width, else `simd_shl` or `simd_shr` of `uK` lanes by `n`, since MIR's wrapping shift reduces the count where x86 clears |
| `_mm_extract_epi32` | `GetLane` of `u32x4` at `imm & 3` |
| `_mm_clmulepi64_si128` | `carryless_mul` at `u128` of lane `imm & 1` of `a` and lane `(imm >> 4) & 1` of `b`, zero-extended, as a `u64x2` of the low and high halves. `#[inline]`, not `always`, until M2 |
| `_mm256_shuffle_epi8`, `_mm256_madd_epi16`, `_mm256_maddubs_epi16`, `_mm256_sad_epu8`, `_mm256_packus_epi16` | The 128-bit body on each 16-byte half. A `simd_swizzle_blocks` intrinsic giving `Swizzle(Some(16), …)` would let O3 select one `vpshufb`; add it when `--notes` shows the halves cost time |
| `_mm256_permute4x64_epi64`, `_mm256_permutevar8x32_epi32`, `_mm256_extracti128_si256`, `_mm256_castsi256_si128` | `simd_swizzle` by the indices the immediate gives, or by `b & 7`; the half at `imm & 1`; the low half |
| `_mm_unpacklo_epi8`, `_mm_unpackhi_epi8`, `_mm_alignr_epi8`, the byte shifts | One `simd_swizzle` of the 32 bytes of both operands, whose indices past the table give 0 |
| `_mm_sad_epu8`, `_mm_madd_epi16`, `_mm_maddubs_epi16`, `_mm256_mulhi_epu16`, packing, `_pdep_u64`, `_pext_u64` | A loop over the lanes' array: no single vector operation says it |
| `_mm256_i32gather_epi32` | `Gather`. O3 declines it, so a caller that inlines it runs on the baseline generator |
| `_mm_prefetch` | Nothing: it changes no value, and MIR has no prefetch. Only the LLVM back end can keep the hint |
| `_mm256_zeroupper` | Nothing: O3 already places `vzeroupper` itself |
| `_mm256_clmulepi64_epi128` (`vpclmulqdq`) | Two `_mm_clmulepi64_si128` bodies, one per half |

The safe intrinsics need no contract: a body is total lane arithmetic. The loads and stores carry
the contracts in the table. Each body is also proved equal to the x86 model's semantics of its
instruction (`x86-model/x86/antt/X86/Insn/Simd/`): that is M1c, and it is what makes mir-llvm's
rows below rest on a proof instead of a test.

The bodies are written: `core/src/arch/x86_64.rt` on the fork's `wip/simd`. Rust passes an
immediate as a constant generic (`_mm_clmulepi64_si128::<0x00>(a, b)`), and the declarations take a
trailing `i32`, so a Rust caller's source does not compile against them yet; the signatures need
`const IMM8: i32` parameters, which the Rust-reach agent owns.

### Detection and `cfg(target_feature)`

The Rust-reach agent owns both. The bodies make every answer correct; the choice is about speed,
and the MIR is shared by both back ends, so the answer has to vary per back end where MIR can't
see it: in `__cpuid_count`, which mir-llvm replaces with the instruction.

- **Rattle's back ends.** `__cpuid_count`'s body reports the features whose intrinsics O3
  compiles to their instruction: `sse2`, `ssse3`, `sse4.1`, `sse4.2`, `popcnt`, and `pclmulqdq`
  once M2 lands. It reports no `avx2` until O3 compiles the AVX2 intrinsics gzippy calls without
  falling back: `_mm256_i32gather_epi32` would take its caller to the baseline generator and run
  slower than the portable path. A feature it reports must be in `Level.antt`'s list or covered by
  every processor the model covers (`docs/THREAT_MODEL_DETAILS.md`); `sse3` is only the second.
- **LLVM.** The real `cpuid` and `xgetbv`, so a release build runs the fastest path the machine
  has.
- **`cfg(target_feature)`** holds for `fxsr`, `sse` and `sse2` on x86-64, as on rustc, and for nothing
  else until a per-back-end MIR exists: a `cfg` changes the MIR both back ends compile.

`#[target_feature]` changes nothing on Rattle's back ends: their code is for the level whatever
the attribute says. mir-llvm reads `MIR.features` and gives the function `"target-features"`.

### Rattle's back end, in stages

1. **Lane by lane, everywhere (exists).** Every `VectorOp` compiles with the baseline and dev
   generators, and most at O3 as SSE and AVX2. M1 adds no MIR, so the new intrinsics compile on
   every generator the day they lower, and the backend's theorem covers them unchanged.
2. **`pclmulqdq` at O3 (M2).**
   - `x86/inst`: the instruction (`66 0F 3A 44 /r ib`, and VEX `vpclmulqdq` on 128 bits) and its
     bytes. The model already proves its decoding (`SimdConvert.antt`), so the encoding proof is
     the existing pattern for one more opcode.
   - `Needs.antt` gains `Feature.pclmulqdq`, and `Level.antt` gains `pclmulqdq`. That strengthens
     the theorem's hypothesis on the processor (`Attempts/Encoded.antt`, `L.all features has`):
     the level becomes x86-64-v3 with PCLMULQDQ, which psABI's x86-64-v3 does not include. Every
     processor the model covers has it (Intel from Haswell, Gracemont, AMD from Zen), so no
     covered machine is lost; `docs/THREAT_MODEL.md`, `THREAT_MODEL_DETAILS.md`,
     `refinement/README.md` and `--processor`'s help text name the new level.
   - Mid gains a carry-less product of two words into two, with its meaning in
     `codegen/common/words/` from `CarrylessMul`'s. Lowering maps `CarrylessMul` at 64 bits or
     less (narrower widths zero-extended), at `u128` when both operands are zero-extended 64-bit
     values, `WideningCarrylessMul` at 64 bits or less, and `EachLane(CarrylessMul)` on `u64x2`,
     to it instead of declining. Selection picks `pclmulqdq` with the halves in its immediate.
   - `heuristics/cost.rt` and `heuristics/vectors.rt` stop pricing these forms as declined, and
     `_mm_clmulepi64_si128` becomes `#[inline(always)]`.
   - Written on `wip/simd`: the instruction (`Whole::Clmul`, 128 bits from registers alone, no
     256-bit or memory form), its bytes, `Needs`, the level, the plain host's CPUID bit, its value
     from the model's `Crypto.run` and the performs proof. Still to write: a Mid operation for the
     product with its meaning in `codegen/common/words/`, lowering of `CarrylessMul` to it, its
     selection and the heuristics. A new Mid operation reaches about 70 files (simplify, the loop
     vectorizer, walk rules), as `Deposit` does.
   - The hypothesis is the program's, not each function's: a function's `#[target_feature]` set
     would have to reach `runs` in every emission proof, and no covered processor lacks
     PCLMULQDQ.
3. **What the `core::arch` bodies reach (M3).** Build each kernel with `--notes`, which names
   every function O3 hands to the baseline generator and why, and give O3 each operation a gzippy
   kernel hands over, smallest first. `Gather` is the known one.
4. **`vpclmulqdq` is not planned for Rattle's back ends.** No code generator reads a processor
   option, Haswell and Zen 1 and 2 lack the instruction, and a binary that used it unconditionally
   would die with `SIGILL` there. It needs a code generator and theorem parametrized by level,
   and dispatch between levels, which is larger than the rest of this plan. Two 128-bit
   `pclmulqdq` per 256 bits is the route; an `asm fn` kernel, which a verdict already selects by
   `--processor`, is the alternative if that is too slow.

**AArch64 has no verified back end.** NEON comes only through LLVM, by the mapping below. A
verified AArch64 generator is its own project, larger than all of this.

### LLVM: what each operation lowers to

mir-llvm lowers by MIR operation, never by a function's path, once the bodies exist: a
`core::arch` body, a `core::simd` call and a hand-vectorized loop reach the same instructions,
and no row trusts a name. Until then the Rust-reach agent's table replaces calls by path; it
retires as each body lands, leaving `__cpuid_count` and `_xgetbv`, which have no MIR meaning.

For `Simd<T, N>` the LLVM type is `<N x iK>` (or `<N x float>`, `<N x double>`). Memory keeps
MIR's layout: a load or store of a vector gives the alignment MIR's layout gives, never LLVM's
default, and a count that is not a power of two (`<3 x i32>` is 16 bytes to LLVM) goes through an
array of lanes.

| MIR | LLVM IR |
|---|---|
| `EachLane(Binary(Add/Sub/Mul, wrapping))`, bit operations on integers | `add`, `sub`, `mul`, `and`, `or`, `xor` on vectors |
| `EachLane(Binary(Add/Sub, saturating))` | `llvm.uadd.sat`, `llvm.sadd.sat`, `llvm.usub.sat`, `llvm.ssub.sat` |
| `EachLane(Binary(Shl/Shr, wrapping))` | `shl`, `lshr` or `ashr` by `count & (width - 1)` |
| `EachLane(Binary(Min/Max))` on integers | `llvm.umin`, `llvm.smin`, `llvm.umax`, `llvm.smax` |
| `EachLane(Binary(Min/Max))` on floats | the scalar rule per lane, `if x.is_nan() \|\| y < x { y } else { x }`, as `fcmp` and `select`; never `llvm.minnum` |
| `EachLane(Binary(Add/Sub/Mul/Div))` on floats, `MulAdd` | `fadd`, `fsub`, `fmul`, `fdiv`; `llvm.fma` |
| `EachLane(Unary(Not))`; `Neg` on integers; `Neg` on floats | `xor` with all ones; `sub` from zero; `fneg` |
| `EachLane` of a cast | `trunc`, `zext`, `sext`, `fptoui.sat`/`fptosi.sat`, `uitofp`/`sitofp`, `fptrunc`, `fpext`, by the cast's mode |
| `EachLane(Binary(CarrylessMul))` on `u64`, and `Wide(WideningCarrylessMul)` and `CarrylessMul` at `u128` of zero-extended `u64`s | `llvm.x86.pclmulqdq` where the function's features have `pclmulqdq`, and `llvm.aarch64.neon.pmull64` with `aes`; otherwise the runtime function |
| `AllOnesIf(Eq/Ne/Lt/…)` | `icmp`, or `fcmp` with `oeq`, `une`, `olt`, `ole`, `ogt`, `oge`, then `sext` |
| `Select(TrueLanes(m), a, b)` | `icmp ne m, 0`, then `select` |
| `Select(TopBits(m), a, b)` | `icmp slt m, 0`, then `select` |
| `Select(SetBits(bits), a, b)` | `bitcast` of `bits` truncated to `iN` to `<N x i1>`, then `select` |
| `Fold(Add/Mul/And/Or/Xor/Min/Max, start, v)` on integers | the scalar operator of `start` and `llvm.vector.reduce.*` of `v` |
| `Fold(Add/Mul, start, v)` on floats | `llvm.vector.reduce.fadd(start, v)` and `fmul`, without `reassoc`, which is the ordered fold |
| `GetLane`, `SetLane` | `extractelement`, `insertelement` |
| `LaneIndices` | the constant vector `<0, 1, …>` |
| `Shuffle(a, b, indices)` | `shufflevector` |
| `Swizzle(None, table, idx)` with a table of 16 bytes, or `Swizzle(Some(16), …)` on `u8x32` | `llvm.x86.ssse3.pshuf.b.128` or `llvm.x86.avx2.pshuf.b` of `table` and `idx` with any index of 16 or more sent to 128; on AArch64 `llvm.aarch64.neon.tbl1` |
| Other `Swizzle`, `ShuffleBy` | `extractelement` per lane, with the out-of-range test; LLVM folds it when the indices are constant |
| `ToBitmask(v)` | `icmp slt v, 0`, `bitcast` `<N x i1>` to `iN`, `zext` to `i64` |
| `ToBools`, `FromArray`, `ToArray`, `Reinterpret` | `icmp`, then a store and load through MIR's layout, `bitcast` |
| `MaskedLoad`, `MaskedStore`, `Gather`, `Scatter` | `llvm.masked.load`, `llvm.masked.store`, `llvm.masked.gather`, `llvm.masked.scatter`, with MIR's alignment |
| `Sha256Rounds`, `Sha256Schedule` | the runtime functions, as now |

`ops_test.sh` runs every construct under the interpreter and LLVM on both targets, and the
differential programs below run each row. The rows stay trusted: a proof would need LLVM's
semantics. M1c narrows what is trusted to "the LLVM intrinsic emits the instruction it names".

### Tests

Each program is in `tools/mir-llvm/tests/programs/`. `scripts/programs.sh` runs it on rustc,
Rattle O3 and LLVM, and `differential.sh` on Rattle dev, Rattle O3, the interpreter and LLVM on
both targets, with identical output. Programs that use an unstable Rust feature build with
rustc's `RUSTC_BOOTSTRAP=1`.

| Program | What it checks |
|---|---|
| `carryless.rs` | `carryless_mul` at every width and `widening_carryless_mul` up to `u64`, against a shift-and-xor loop, on edge values (0, 1, all ones, the top bit alone, the CRC polynomials) |
| `crc32_clmul.rs` | A CRC-32 that folds 16-byte blocks by `widening_carryless_mul` and `std::simd`, against a table CRC-32, on every length from 0 to 4,096 |
| `memchr_simd.rs` | `memchr` over 16-byte blocks by `simd_eq` and `to_bitmask`, against `iter().position`, at 17 starting offsets, every length and four needles |
| `arch_lanes.rs` (M1b) | Every body in the table on edge inputs: immediates 0, width − 1, width, 255 and 256; shuffle indices with the top bit set; `set` against `setr` order; `simd_carryless_mul` in `u64x2` |
| `crc32_pclmul.rs`, `memchr_sse2.rs` (M1b) | gzippy's and `memchr`'s kernels, with `core::arch` and detection, as written for rustc |

## What it costs the upstream-identical claim

[power.md](power.md) says `compiler/backend` is byte for byte upstream's. It already differs by
one line: `runtime/src/calls.rt` gained `sched_setaffinity` (fork commit `f69a3b100`).

- **M1, M1b and M1c change no file under `compiler/backend`.** They change `compiler/resolve`,
  `compiler/lower`, `compiler/proving`, `logic/checker`, `library/core` and `library/std`, which
  the fork already changes.
- **M2 changes `compiler/backend`:** `x86/inst`, `x86/encode`, the Mid IR, lowering, selection,
  emission, `heuristics`, `Level.antt` and `Needs.antt`, and their proofs.
- **What is lost:**
  - the theorem is no longer upstream's word for word. Its hypothesis on the processor gains
    PCLMULQDQ, which every covered processor has, and it is re-proved on every bootstrap;
  - upstream's back-end fixes no longer merge without conflict in the files M2 touches. Upstream
    is a research preview with no maintenance promised, so the expected cost is small;
  - the F0 CI job that fails on any difference from upstream becomes a check against a listed set
    of fork changes, and [power.md](power.md)'s row "byte-identical" becomes "re-proved, with
    the listed changes".
- **What is kept:** a program that uses no carry-less product compiles to the same bytes, which
  `scripts/unchanged.sh` checks on the programs it is given before each push.

## Milestones

Days are agent-days with the fast loop, as in [rust-reach.md](rust-reach.md). All are estimates.
Every milestone ends with the kernels under "Measurements" run again on `scripts/bench-quiet.sh`
against `rustc -O`, and a release build that got slower is a failure.

| Milestone | Work | Proof work | Days (estimate) |
|---|---|---|---|
| M1: carry-less product from source | The pieces in the M1 table, `carryless.rs`, `crc32_clmul.rs`, `memchr_simd.rs` | The `Lang.antt` rows; the methods' `ensures` in `core` | 2 |
| M1b: `core::arch` bodies | The table above, once the Rust-reach agent's declarations land; `simd_swizzle_blocks`; `arch_lanes.rs`, `crc32_pclmul.rs`, `memchr_sse2.rs` | Contracts for the loads and stores; the bodies proved with `core` | 5 |
| M1c: bodies against the model | Each body equal to the x86 model's semantics of its instruction | One lemma per instruction over the model's `Insn/Simd` definitions | 5 |
| M2: `pclmulqdq` at O3 | Instruction, encoding, level, Mid operation, lowering, selection, heuristics, threat model | The encoding (decoding is proved); the Mid operation's meaning against `CarrylessMul`'s; the lowering and selection rules, as for `pmuludq` | 7 |
| M3: O3 coverage for gzippy's kernels | Whatever `--notes` shows falls back, starting with `Gather` | One lowering rule and its proof each | 2–6 |
| LLVM vectors | The table above in `tools/mir-llvm` (the LLVM agent) | None: trusted, checked by `ops_test.sh` and the programs | 5 ([rust-reach.md](rust-reach.md), step 5) |

## Measurements

`bench/simd_rebase.rs` is gzippy's `matchfinder_rebase` over 65,536 entries, 100,000 times.
`bench/simd_crc32.rs` is a slicing-by-16 table CRC-32, crc32fast's portable path, over 1 MiB 400
times. `bench/simd_memchr.rs` is `iter().position` over 1 MiB, 1,000 times. Run them with
`scripts/bench-quiet.sh bench/simd_*.rs`; a `core::arch` CRC-32 joins them with M1b.

Medians of 11 quiet rounds on the performance cores, `x86-64-v3`, release builds, before any of
this plan (the build host's compiler and mir-llvm, 2026-12-20):

| Kernel | Rattle O3 | LLVM | LLVM, no `noalias` | `rustc -O` |
|---|---|---|---|---|
| `simd_rebase` | **178.8 ms** | 2,996.3 ms | 2,980.6 ms | 179.9 ms |
| `simd_crc32` (table) | **69.2 ms** | 84.5 ms | 84.3 ms | 142.0 ms |
| `simd_memchr` (`position`) | 129.7 ms | 220.3 ms | 221.0 ms | **117.1 ms** |

- **Rattle O3's loop vectorizer already takes `matchfinder_rebase`**, and matches `rustc -O`.
  Nothing in this plan is needed for it on Rattle's back end.
- **LLVM runs the rebase 17 times slower** than either. The loop stays scalar there; the slice
  iterator's missing `nonnull` ([gzippy-port.md](gzippy-port.md)) is the known suspect. This is
  the LLVM back end's largest gap measured on gzippy's kernels.
- The table CRC-32 is where gzippy's decode spends without `pclmulqdq`; Rattle O3 leads both.
- `position` is a loop with an early exit, which no compiler here vectorizes; `memchr` needs
  explicit lanes, M1b's `memchr_sse2.rs`.
