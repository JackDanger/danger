# `core::arch`

`core::arch::x86_64` has x86-64's vector types and intrinsics, and `core::arch::aarch64` AArch64's
NEON, AES and CRC32 ones, with Rust's names and signatures. `std::arch::x86_64` and
`std::arch::aarch64` are the same modules, and `std::arch::detect` finds the processor's features at
run time for `is_x86_feature_detected!` and `is_aarch64_feature_detected!`.

## What a program gets

- **The types** `__m128i`, `__m128` and `__m128d` are 16 bytes aligned to 16, and `__m256i`, `__m256`
  and `__m256d` are 32 bytes aligned to 32. Lane 0 is at the lowest address, as on the processor.
- **Each intrinsic has a body in `core::simd`'s portable operations,** which says what the
  instruction does lane by lane, so every back end compiles a program that calls one, even where
  detection would never let it run. `_mm_prefetch` and `_mm256_zeroupper` change no value, so their
  bodies do nothing. The two packed float conversions use scalar casts in lane
  order where LLVM does not select a vector instruction. The SHA-256 steps are still
  declared in an `unsafe extern "Rattle"` block, so on Rattle's back ends a program that calls one
  fails to link, with "no object defines `core::arch::x86_64::extern-NAME`".
- **Those that read or write memory are `unsafe`, and the others are safe,** as in Rust since 1.87.
  Rust lets a function call a safe one only where its features are enabled, and x86-64's baseline,
  `fxsr`, `sse` and `sse2`, is enabled everywhere.
- **One with an immediate has Rust's signature exactly:** the const parameter's name and type, such
  as `IMM8: i32`, `IMM1`, `IMM5`, `SCALE` or `STRATEGY`, `#[rustc_legacy_const_generics(N)]` at
  Rust's position, and Rust's `#[target_feature]`, so `_mm_srli_si128::<8>(x)` and
  `_mm_srli_si128(x, 8)` both compile. The dialect makes calling a `#[target_feature]` function
  `unsafe`, so call one from a function with `#[target_feature]`, whose body may call it, or in an
  `unsafe` block, unless it names only baseline features: `fxsr`, `sse` and `sse2` on x86-64, `neon`
  and `fp` on AArch64, which rustc always enables, so a call of `_mm_srli_si128` needs no `unsafe`.
  The body reads the immediate as the instruction does, `IMM8 & 0xff`, so an
  immediate that Rust refuses as out of range is masked here. The others take no
  `#[target_feature]` yet, so any function may call them, and a back end must not emit the
  instruction in a function that lacks its features.
- **`__cpuid`, `__cpuid_count` and `_xgetbv` report no features** on Rattle's back ends. Detection
  then answers false, but for the baseline's `fxsr`, `sse` and `sse2`, for which
  `is_x86_feature_detected!` answers true without asking, so code that checks for anything else
  takes its portable path. MIR has no arbitrary value, so
  their result is a constant there. `core`'s and `std`'s builds list `arch-x86_64` and
  `arch-detect` as unproved, and no verdict covers a program that reaches them.
- **`target_feature` holds in a `cfg` for `fxsr`, `sse` and `sse2`,** x86-64's baseline, as on
  rustc, so crc32fast's `pclmulqdq` module and memchr's SSE2 one are compiled. No other holds,
  since a `cfg` changes the MIR that every back end compiles.

## For the LLVM back end

- **A function with `#[target_feature]`** has a line in `MIR.features`, which `rattle mir` writes
  beside each crate's MIR when any function has the attribute: `features ID NAMES`, where `ID` is
  the MIR function's id in hex, as in `MIR.unwind`, and `NAMES` are Rust's names joined by commas
  in the order written, such as `pclmulqdq,sse4.1,ssse3`. The baseline features, `fxsr`, `sse`,
  `sse2`, `neon` and `fp`, are left out, and a function that names only those has no line, so a
  line names only x86-64's features or only AArch64's. A closure in such a function has
  its own line with the same names, since Rust's closures inherit them. Emit
  `"target-features"="+pclmulqdq,+sse2,+sse4.1,+ssse3"` from it. `MIR.features` is absent when no
  function has the attribute, so other programs' MIR and files are unchanged.
- **A call of an intrinsic with a body** names `core::arch::x86_64::NAME`, whose MIR is in `core`'s.
  Compiling the body is correct, lane by lane; replacing the call by the row's LLVM is faster, and
  its id is the path's `ItemId` as below, with the segment `NAME` in place of `extern-NAME`.
- **A call of a declared intrinsic** names a function that has no MIR. Its id is the `ItemId` of
  the path `core::arch::x86_64::extern-NAME`: FNV-1a from `0xcbf29ce484222325`, over each of the
  segments `core`, `arch`, `x86_64` and `extern-NAME`, each followed by the byte `0xff`. For
  `_mm_set_epi64x` that is `0x9e3a108a3e25e2fd`. Replace the call by the row's LLVM. "IR" means
  ordinary instructions on the vector type.
- **An immediate is the call's const generic argument,** not an operand, and the row's `imm` is
  that argument.
- **`__cpuid_count` and `_xgetbv` have bodies,** so their MIR is in `core`'s and its name is
  `core::arch::x86_64::__cpuid_count` or `core::arch::x86_64::_xgetbv`. Replace a call of either
  by the row's LLVM, or detection answers false.

| Intrinsic | Needs | LLVM |
|---|---|---|
| `__cpuid_count(leaf, sub_leaf)` | | inline asm `cpuid`, `={ax},={bx},={cx},={dx},{ax},{cx}` |
| `__cpuid(leaf)` | | its body calls `__cpuid_count(leaf, 0)` |
| `_xgetbv(xcr)` | `xsave` | `llvm.x86.xgetbv` |
| `_mm_prefetch::<STRATEGY>(p)` | `sse` | `llvm.prefetch.p0`: write 1 for `_MM_HINT_ET0` and `ET1` (7, 6), else 0; locality 3, 2, 1, 0 for `T0`, `T1`, `T2`, `NTA`, and 3, 2 for `ET0`, `ET1`; cache 1 |
| `_mm_loadu_ps`, `_mm_storeu_ps` | `sse` | IR: `load`, `store` of `<4 x float>`, `align 1` |
| `_mm_load_si128`, `_mm_store_si128` | `sse2` | IR: `<2 x i64>`, `align 16` |
| `_mm_loadu_si128`, `_mm_storeu_si128` | `sse2` | IR: `<2 x i64>`, `align 1` |
| `_mm_lddqu_si128` | `sse3` | IR: `load` of `<2 x i64>`, `align 1` |
| `_mm_storel_epi64` | `sse2` | IR: `store` of lane 0 as `i64`, `align 1` |
| `_mm_setzero_si128`, `_mm_set1_epi8/16/32`, `_mm_set1_epi64x`, `_mm_set_epi64x`, `_mm_set_epi32`, `_mm_setr_epi32`, `_mm_set_epi8`, `_mm_setr_epi8` | `sse2` | IR: `insertelement`, or a constant vector. `set` lists the highest lane first, `setr` the lowest |
| `_mm_cvtsi32_si128`, `_mm_cvtsi64_si128` | `sse2` | IR: `insertelement` into zero, lane 0 |
| `_mm_cvtsi128_si32`, `_mm_cvtsi128_si64` | `sse2` | IR: `extractelement`, lane 0 |
| `_mm_and_si128`, `_mm_or_si128`, `_mm_xor_si128` | `sse2` | IR: `and`, `or`, `xor` |
| `_mm_andnot_si128(a, b)` | `sse2` | IR: `and (xor a, -1), b` |
| `_mm_add_epi8/16/32/64`, `_mm_sub_epi8` | `sse2` | IR: `add`, `sub` on `<16 x i8>`, `<8 x i16>`, `<4 x i32>`, `<2 x i64>` |
| `_mm_min_epu8`, `_mm_max_epu8` | `sse2` | `llvm.umin.v16i8`, `llvm.umax.v16i8` |
| `_mm_cmpeq_epi8` | `sse2` | IR: `icmp eq`, then `sext` |
| `_mm_movemask_epi8` | `sse2` | `llvm.x86.sse2.pmovmskb.128` |
| `_mm_slli_si128`, `_mm_srli_si128` | `sse2` | IR: `shufflevector` with zero, by `imm & 0xff` bytes; 16 or more gives zero |
| `_mm_slli_epi16/32/64`, `_mm_srli_epi16/32/64` | `sse2` | `llvm.x86.sse2.pslli.w/d/q`, `llvm.x86.sse2.psrli.w/d/q` |
| `_mm_shuffle_epi32` | `sse2` | IR: `shufflevector` of `<4 x i32>`, two bits of `imm` per lane |
| `_mm_unpacklo_epi8`, `_mm_unpackhi_epi8`, `_mm_unpacklo_epi64`, `_mm_unpackhi_epi64` | `sse2` | IR: `shufflevector` |
| `_mm_sad_epu8` | `sse2` | `llvm.x86.sse2.psad.bw` |
| `_mm_madd_epi16` | `sse2` | `llvm.x86.sse2.pmadd.wd` |
| `_mm_extract_epi16` | `sse2` | IR: `extractelement` of `<8 x i16>` at `imm & 7`, then `zext` |
| `_mm_shuffle_epi8` | `ssse3` | `llvm.x86.ssse3.pshuf.b.128` |
| `_mm_maddubs_epi16` | `ssse3` | `llvm.x86.ssse3.pmadd.ub.sw.128` |
| `_mm_alignr_epi8::<IMM8>(a, b)` | `ssse3` | IR: `shufflevector` of `b` then `a`, from byte `imm`; 32 or more gives zero |
| `_mm_blendv_epi8` | `sse4.1` | `llvm.x86.sse41.pblendvb` |
| `_mm_blend_epi16` | `sse4.1` | IR: `shufflevector` of `<8 x i16>`, one bit of `imm` per lane |
| `_mm_extract_epi32`, `_mm_extract_epi64` | `sse4.1` | IR: `extractelement` at `imm & 3`, `imm & 1` |
| `_mm_testz_si128` | `sse4.1` | `llvm.x86.sse41.ptestz` |
| `_mm_clmulepi64_si128` | `pclmulqdq` | `llvm.x86.pclmulqdq` |
| `_mm_sha256rnds2_epu32`, `_mm_sha256msg1_epu32`, `_mm_sha256msg2_epu32` | `sha` | `llvm.x86.sha256rnds2`, `llvm.x86.sha256msg1`, `llvm.x86.sha256msg2` |
| `_mm_sha1rnds4_epu32`, `_mm_sha1nexte_epu32`, `_mm_sha1msg1_epu32`, `_mm_sha1msg2_epu32` | `sha` | `llvm.x86.sha1rnds4`, `llvm.x86.sha1nexte`, `llvm.x86.sha1msg1`, `llvm.x86.sha1msg2` |
| `_mm_aesenc_si128`, `_mm_aesenclast_si128`, `_mm_aesdec_si128`, `_mm_aesdeclast_si128`, `_mm_aesimc_si128`, `_mm_aeskeygenassist_si128` | `aes` | `llvm.x86.aesni.aesenc`, `aesenclast`, `aesdec`, `aesdeclast`, `aesimc`, `aeskeygenassist` |
| `_mm256_zeroupper` | `avx` | `llvm.x86.avx.vzeroupper` |
| `_mm256_loadu_pd`, `_mm256_storeu_pd` | `avx` | IR: `<4 x double>`, `align 1` |
| `_mm256_set1_pd`, `_mm256_add_pd` | `avx` | IR: a splat, `fadd` |
| `_mm256_min_pd` | `avx` | `llvm.x86.avx.min.pd.256` |
| `_mm256_cmp_pd` | `avx` | `llvm.x86.avx.cmp.pd.256`, with `imm & 0x1f` |
| `_mm256_movemask_pd` | `avx` | `llvm.x86.avx.movmsk.pd.256` |
| `_mm256_cvtps_pd`, `_mm256_cvtpd_ps` | `avx` | IR: `fpext`, `fptrunc` |
| `_mm256_loadu_si256`, `_mm256_storeu_si256` | `avx` | IR: `<4 x i64>`, `align 1` |
| `_mm256_lddqu_si256` | `avx` | IR: `load` of `<4 x i64>`, `align 1` |
| `_mm256_setzero_si256`, `_mm256_set1_epi8/16/32`, `_mm256_set1_epi64x`, `_mm256_set_epi64x`, `_mm256_set_epi32`, `_mm256_setr_epi32`, `_mm256_set_epi8`, `_mm256_setr_epi8`, `_mm256_set_m128i` | `avx` | IR: as the 128-bit ones |
| `_mm256_castsi128_si256` | `avx` | IR: `shufflevector`; the upper half is undefined in Rust, and zero is a correct choice |
| `_mm256_castsi256_si128` | `avx` | IR: `shufflevector`, the lower half |
| `_mm256_insertf128_si256` | `avx` | IR: `shufflevector`, the half at `imm & 1` |
| `_mm256_and_si256`, `_mm256_andnot_si256`, `_mm256_or_si256`, `_mm256_xor_si256`, `_mm256_add_epi8/16/32/64`, `_mm256_sub_epi8`, `_mm256_mullo_epi16` | `avx2` | IR: as the 128-bit ones, `mul` on `<16 x i16>` |
| `_mm256_subs_epu8` | `avx2` | `llvm.usub.sat.v32i8` |
| `_mm256_min_epu8`, `_mm256_max_epu8` | `avx2` | `llvm.umin.v32i8`, `llvm.umax.v32i8` |
| `_mm256_mulhi_epu16` | `avx2` | IR: `zext` to `<16 x i32>`, `mul`, `lshr` 16, `trunc` |
| `_mm256_madd_epi16`, `_mm256_maddubs_epi16`, `_mm256_sad_epu8` | `avx2` | `llvm.x86.avx2.pmadd.wd`, `llvm.x86.avx2.pmadd.ub.sw`, `llvm.x86.avx2.psad.bw` |
| `_mm256_cmpeq_epi8/16/32`, `_mm256_cmpgt_epi8/16` | `avx2` | IR: `icmp eq`, `icmp sgt`, then `sext` |
| `_mm256_movemask_epi8` | `avx2` | `llvm.x86.avx2.pmovmskb` |
| `_mm256_shuffle_epi8` | `avx2` | `llvm.x86.avx2.pshuf.b` |
| `_mm256_blendv_epi8` | `avx2` | `llvm.x86.avx2.pblendvb` |
| `_mm256_packus_epi16` | `avx2` | `llvm.x86.avx2.packuswb` |
| `_mm256_permutevar8x32_epi32` | `avx2` | `llvm.x86.avx2.permd` |
| `_mm256_permute4x64_epi64` | `avx2` | IR: `shufflevector` of `<4 x i64>`, two bits of `imm` per lane |
| `_mm256_slli_epi16/32/64`, `_mm256_srli_epi16/32/64` | `avx2` | `llvm.x86.avx2.pslli.w/d/q`, `llvm.x86.avx2.psrli.w/d/q` |
| `_mm256_extracti128_si256`, `_mm256_inserti128_si256` | `avx2` | IR: `shufflevector`, the half at `imm & 1` |
| `_mm256_broadcastsi128_si256` | `avx2` | IR: `shufflevector` of `<2 x i64>` by `0, 1, 0, 1` |
| `_mm256_i32gather_epi32::<SCALE>(p, offsets)` | `avx2` | `llvm.x86.avx2.gather.d.d.256`, with a zero source and an all-ones mask |
| `_mm256_clmulepi64_epi128` | `vpclmulqdq` | `llvm.x86.pclmulqdq.256` |
| `_bzhi_u32`, `_bzhi_u64` | `bmi2` | `llvm.x86.bmi.bzhi.32`, `llvm.x86.bmi.bzhi.64` |
| `_pdep_u32`, `_pdep_u64`, `_pext_u32`, `_pext_u64` | `bmi2` | `llvm.x86.bmi.pdep.32/64`, `llvm.x86.bmi.pext.32/64` |

`_MM_SHUFFLE`, `has_cpuid` and `__get_cpuid_max` have ordinary bodies, and the constants
`_MM_HINT_*` and `_CMP_*` have Rust's values.

## AArch64

`core::arch::aarch64` follows the same convention: every intrinsic has a body, its path is
`core::arch::aarch64::NAME`, and an immediate is a const parameter with Rust's name (`N` or `LANE`)
and `#[rustc_legacy_const_generics]`. The NEON ones carry Rust's `#[target_feature(enable = "neon")]`,
which is baseline, so they are safe and write no line. `vmull_p64`, `vmull_high_p64` and the
`__crc32*` carry no `#[target_feature]`, since a line naming `aes` or `crc` in `core`'s
`MIR.features` would be read by every x86-64 build, so the row's needs stand for it.

`std::arch::detect::getauxval(kind)` has a body that answers 0. On AArch64, replace a call by the
value of the auxiliary vector's entry `kind` (`AT_HWCAP` 16, `AT_HWCAP2` 26), which the runtime's
start already walks, or `is_aarch64_feature_detected!` answers false.

| Intrinsic | Needs | LLVM |
|---|---|---|
| `vld1q_u8/u16/u32/u64`, `vst1q_u8/u16/u32/u64` | `neon` | IR: `load`, `store` of `<16 x i8>`, `<8 x i16>`, `<4 x i32>`, `<2 x i64>`, `align 1` |
| `vdupq_n_u8/u16/u32/u64` | `neon` | IR: a splat |
| `vceqq_u8`, `vcgtq_u8`, `vcltq_u8` | `neon` | IR: `icmp eq`, `ugt`, `ult`, then `sext` |
| `vceqzq_u8`, `vcgtq_u16`, `vcgtq_u64` | `neon` | Compare with zero or compare unsigned lanes, then sign-extend the mask |
| `vbslq_u32(mask, a, b)` | `neon` | Select bits with `b ^ (mask & (a ^ b))` |
| `vandq_u8/u64`, `vorrq_u8/u64`, `veorq_u8/u64`, `vbicq_u8(a, b)` | `neon` | IR: `and`, `or`, `xor`; `and a, (xor b, -1)` |
| `vaddq_u8/u32/u64`, `vsubq_u8` | `neon` | IR: `add`, `sub` |
| `vaddlv_u8` | `neon` | Zero-extend all eight lanes to 16 bits before `llvm.vector.reduce.add.v8i16` |
| `vzip1q_u32`, `vzip2q_u32` | `neon` | Interleave the low or high pair of lanes with `shufflevector` |
| `vmaxvq_u8`, `vminvq_u8` | `neon` | `llvm.vector.reduce.umax.v16i8`, `llvm.vector.reduce.umin.v16i8` |
| `vmaxvq_u16` | `neon` | `llvm.vector.reduce.umax.v8i16` |
| `vld1_f32`, `vst1_f32`, `vld1q_f64`, `vst1q_f64` | `neon` | Load or store exactly two lanes at alignment 1 |
| `vcvt_f64_f32`, `vcvt_f32_f64` | `neon` | `fpext` and `fptrunc` on two lanes |
| `vdupq_n_f64`, `vaddq_f64`, `vcltq_f64` | `neon` | Splat, `fadd` and ordered `fcmp olt` with sign extension |
| `vminq_f64` | `neon` | `llvm.minimum.v2f64` propagates NaNs and selects negative zero when both operands are zero |
| `vpmaxq_u8` | `neon` | `llvm.aarch64.neon.umaxp.v16i8` |
| `vpaddq_u8` | `neon` | `llvm.aarch64.neon.addp.v16i8` |
| `vaesdq_u8`, `vaesimcq_u8` | `aes` | `llvm.aarch64.crypto.aesd`, `llvm.aarch64.crypto.aesimc` |
| `vaeseq_u8`, `vaesmcq_u8` | `aes` | `llvm.aarch64.crypto.aese`, `llvm.aarch64.crypto.aesmc` |
| `vqtbl1q_u8` | `neon` | `llvm.aarch64.neon.tbl1.v16i8`; an index of 16 or more gives 0 |
| `vshrn_n_u16::<N>` | `neon` | IR: `lshr` by `N`, `trunc` to `<8 x i8>` |
| `vshlq_n_u8/u64::<N>`, `vshrq_n_u8/u64::<N>` | `neon` | IR: `shl`, `lshr`; a right shift by the lane width gives 0 |
| `vreinterpretq_*`, `vreinterpret_u64_u8` | `neon` | IR: `bitcast` |
| `vgetq_lane_u8/u16/u32/u64::<LANE>`, `vget_lane_u64::<LANE>` | `neon` | IR: `extractelement` |
| `vget_low_u8`, `vget_high_u8` | `neon` | IR: `shufflevector`, the half |
| `vextq_u8::<N>(a, b)` | `neon` | IR: `shufflevector` of `a` then `b`, from byte `N` |
| `vmull_p64`, `vmull_high_p64` | `aes` | `llvm.aarch64.neon.pmull64`, of the high lanes for `high` |
| `__crc32b/h/w/d`, `__crc32cb/ch/cw/cd` | `crc` | `llvm.aarch64.crc32b/h/w/x`, `llvm.aarch64.crc32cb/ch/cw/cx` |

## Adding one

Copy its signature from Rust's `core::arch::x86_64` or `core::arch::aarch64`, in stdarch's
`crates/core_arch/src/x86` or `src/aarch64`: an
immediate stays a const parameter with its `#[rustc_legacy_const_generics(N)]` and its
`#[target_feature]`. Give it a body in `core::simd`'s operations that reads the immediate as
`IMM8 & 0xff`, and add its row here. A crate that names one that is missing stops at "cannot find".
