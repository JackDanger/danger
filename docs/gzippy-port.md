# Porting gzippy to Danger

## Run the current port

On [gzippy’s Danger branch](https://github.com/JackDanger/gzippy/tree/danger),
run these commands at the repository root with Rust, Danger 0.1.20 or
newer, and Python 3 installed.

```sh
danger
danger check
danger test
danger build --release --locked --bin gzippy
python3 danger/scripts/roundtrip.py target/release/gzippy
```

On gzippy's `main`, `danger check` type-checks the Rust package. On
`danger`, it finds five models in the source tree. A fresh install
explores their default schedules locally. If you configured Rattle or a
build host, Danger uses the MIR explorer inside the package by default, which
[refuses some passes](explorer.md#passes-the-mir-explorer-cannot-give).
Run `danger check --explorer local` and `danger test --explorer local`
to reproduce the isolated checks below without building the package.
Run `danger check --cargo` to type-check the package separately.
The normal release build uses Cargo and rustc. The round-trip test
exchanges gzip streams with Python's gzip implementation using one and
four workers.

### Which part of the port am I building?

The [manifest](https://github.com/JackDanger/gzippy/blob/6117fc04/Cargo.toml#L58-L86)
points the library and executable at `src/lib.dg` and `src/main.dg`.
With the default features, those files have explicit paths to Rust-compatible
modules. For example, [the scheduler](https://github.com/JackDanger/gzippy/blob/6117fc04/src/infra/mod.dg)
imports `ring.dg` directly. Cargo and default Danger produce the
[same executable](../bench/gzippy-2026-12-22/README.md#which-compiler-ran).

On Linux with the Rattle toolchain, build the other configurations separately.

```sh
danger build --release --locked --backend rattle-o3 -o target/gzippy-rattle
danger build --release --locked --backend llvm -o target/gzippy-llvm
python3 danger/scripts/roundtrip.py target/gzippy-rattle
python3 danger/scripts/roundtrip.py target/gzippy-llvm
```

Both commands apply `[package.metadata.danger.rattle]`. They enable the
`danger` configuration, use ten local libraries and omit four unused
dependencies. The scheduler imports `reorder_window.dg`, which declares
the model and exports the same production helpers from `ring.dg`.
Passing `--features danger` to rustc alone leaves module resolution to
rustc, which looks for `.rs` files. Use the backend flags above for the port.
Use `danger check` to explore schedules separately.

### Reproduce a missed wakeup

```sh
danger check --variant skip_recheck
```

The consumer checks for a result, the producer publishes it and then the
consumer goes to sleep without checking again. This deliberately broken
variant prints the deadlocking schedule and exits with status 1. The full
`danger test` run succeeds when it finds that deadlock and all the other
declared outcomes. Use `danger test --list --json` to get a replay command
for each case or `danger test --module infra::reorder_window` to focus on one model.

| Module | Expectations | What it checks |
|---|---:|---|
| `infra::reorder_window` | 9 | Slot reuse, ordered writes, cancellation and termination |
| `infra::writer_wake` | 10 | Parking, notification and stale wake tokens |
| `decompress::parallel::priority_dispatch` | 6 | Priority and exactly-once dispatch for queued tasks |
| `decompress::parallel::window_handoff` | 6 | The writer sees the resolved window at the actual decode start |
| `decompress::parallel::completion` | 8 | A waiter sees a result before returning and cannot miss publication |

All 39 local outcomes matched in the [tested implementation](https://github.com/JackDanger/gzippy/tree/6117fc04).
The models explore bounded, sequentially consistent schedules in isolation.
With these repositories checked out side by side, run `proofs/check.sh`
in gzippy to check [57 declarations](https://github.com/JackDanger/gzippy/blob/danger/proofs/README.md)
using Danger's own AnTT checkout. These include reuse across any positive
ring width. Neither check covers the entire codec, I/O or native memory ordering.

### Checking inside the package

With the Linux toolchain, the MIR explorer passed all five default
models on the same commit. It checks the lowered model inside the crate.
These runs used coarse steps, atomic operations for selected library
calls, fresh heap addresses and the default limit of 16 recent writes
for atomic reads. The explorer merges states that differ only in time.

| Model | States | Transitions |
|---|---:|---:|
| `writer_wake` | 511 | 1,057 |
| `completion` | 83,668 | 191,347 |
| `priority_dispatch` | 66,390 | 138,544 |
| `window_handoff` | 3,389 | 9,089 |
| `reorder_window` | 242,287 | 673,337 |

The old 200,000-state default stopped `reorder_window` before a verdict.
Depth-first exploration and a breadth-first rerun with `--max-states 262144`
both reached the counts above. To check the model with the current
unlimited default and then inspect a lost wakeup, run

```sh
danger check --explorer mir --module reorder_window
danger check --explorer mir --module completion --variant skip_recheck --max-states 750000 -- --depth-first
```

The second command exits with status 1. After 130,216 states, MIR found
a fair cycle that violates `no_lost_wake`. The consumers can repeat a
timed wait forever. The local model instead blocks on the notification
and reports a deadlock. The branch's `expect` line for this variant
matches the local verdict. A MIR suite that expects a deadlock will
report the different verdict.

### What got faster

The [latest comparison](../bench/gzippy-2026-12-21/README.md)
tested one, four and eight workers. At eight workers the LLVM port
cut compression time by 13.8% at level 1 and 12.7% at level 6, and
decode time by 28.8%. At one worker level 6 took 5.5% longer and
decode changed by under 2 ms. The [profiles](../bench/gzippy-2026-12-21/README.md#inside-level-6)
show that single-worker and parallel gzippy spend their time in
different match finders.

The [first end-to-end comparison](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#end-to-end)
ran six builds in rotating order for 24 rounds on eight AMD EPYC 7282 cores.
The port built with Danger LLVM compressed Silesia at level 1 in 398 ms,
down from 448 ms before the scheduling changes. At level 6 the median
fell from 1,010 to 892 ms. Decoding the reference gzip took 187 ms,
down from 264 ms. All builds produced the same bytes in each workload.
On [five more gzip streams](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#five-more-gzip-streams),
decode times ranged from 9.2% lower on mixed files to 3.1% higher
on a different encoding of Silesia. [Tuning both compilers for Zen 2](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#tuning-for-the-test-cpu)
helped LLVM compress at level 6 but slowed its reference decode.

The fastest level 6 build used the new scheduler and rustc at 870 ms.
The updated code built through Cargo and through `danger build` produced
identical binaries. An [earlier comparison](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#what-changed-in-gzippy)
isolates the scheduling changes and includes an Intel repeat.

We also held the portable source fixed and changed the compiler. A
[two-element array loop](llvm-backend.md#fixed-size-array-loops)
in the fast parser now unrolls. At level 1 this saved 1.50 billion
user instructions per run on AMD. The median dropped from 448.99 to
399.09 ms. Rattle took 417.17 ms and rustc took 417.62 ms in that batch.
In a second batch rustc finished 9 ms ahead of Danger LLVM. At level 6
the change had little effect on the instruction count.

With x86-64 paths enabled, [narrowing the stored value](llvm-backend.md#narrow-integer-offsets)
cut the time spent initializing marker entries. The [reference stream](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#isolating-the-compiler-change)
decoded in 189.23 ms, down from 399.28 ms. In the same batch rustc took
269.98 ms, rustc targeting x86-64-v3 took 218.62 ms, and Rattle took
216.70 ms. An alternative encoding of the same input hardly touched
the affected loop, and the improvement disappeared. The five additional
streams include a Parquet file where rustc finished 73 ms ahead of LLVM.

### Direct CLI builds on Linux

Use [Danger with Cargo port support](https://github.com/JackDanger/danger/commit/e88bc9d9)
and [gzippy with its port configuration](https://github.com/JackDanger/gzippy/commit/761d2b26)
or later. With the [Linux toolchain](backends.md) on an x86-64-v3 machine,
run the following in the gzippy checkout.

```sh
danger build --release --locked --bin gzippy
danger build --release --locked --backend rattle-o3 -o target/gzippy-rattle
danger build --release --locked --backend llvm -o target/gzippy-llvm
python3 danger/scripts/roundtrip.py target/gzippy-rattle
python3 danger/scripts/roundtrip.py target/gzippy-llvm
```

The first command uses rustc. The two other builds use the in-tree
Rattle compiler, local replacement dependencies and `--unproved`.
Cargo runs the project's build scripts, enabling the x86 assembly kernel.
The [direct measurements](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#direct-cli-builds)
include 24 rounds on the reference file and 12 on each of five more streams.
In these runs the port [batches writes](https://github.com/JackDanger/gzippy/commit/35b17e9b)
and the allocator [reuses whole segments](../rattle/rattle/library/heap/README.md).
The changes let LLVM decode a compressed Parquet file in 599 ms, within
6 ms of rustc. The [allocator proof](../rattle/rattle/library/heap/proofs/Segment/Pages.antt)
checks the contracts on both branches of segment allocation and return.
The pool still holds at most 64 empty segments and a single spare.

Use the [standalone scripts](https://github.com/JackDanger/gzippy/blob/danger/danger/README.md#building-with-rattle-on-linux)
with `--archless` to reproduce the portable tests. The program's models
and iterator proofs do not give a verdict on the whole executable.

## Original port assessment

The following measurements describe the starting revision listed below.
The objective for the independent compiler port is to use gzippy’s Rust
codec and keep its vendored C libraries as test oracles. The ordinary
Cargo build retains gzippy’s existing dependency choices.

Each claim is marked:

- **measured**: compiled or run on CT 222, as "What compiles" describes.
- **read**: read in gzippy's code at the path given, under `src/`.
- **inferred**: a judgment the code does not settle.

**Last measured:**
- gzippy `9ed28a254`;
- for the front end and Rattle's back ends, the fork's dev compiler `d0e08b12`, built from
  `612ccab9d`;
- for LLVM, the trusted compiler and `tools/mir-llvm` at `907d34a87`.

## What gzippy is

**read**, counting the default features (`pure-rust-inflate`, `near-opt-bt-probebudget`) on
x86-64 Linux, with `cfg` evaluated and test code removed:

| Part | Lines | What it is |
|---|---|---|
| Parallel single-member decoder (`decompress/parallel`) | 30,157 | rapidgzip's design: speculative chunk decoding with markers, window propagation, a thread pool, an ordered writer |
| Inflate engines (`decompress/inflate`, `decompress/*.rs`, `bgzf`) | about 16,000 | a libdeflate-style fast loop, a resumable decoder, BGZF and multi-member paths |
| Encoder (`compress/deflate`, `compress/ldx`, `compress/*.rs`) | about 28,800 | a libdeflate port for levels 2 to 9, a fast level 1, zopfli-style levels, the parallel scheduler |
| CLI, `infra`, `backends` | about 4,700 | gzip-compatible flags, file handling, signals |
| **Total** | about 80,750 (48,319 non-blank, non-comment) | 160 of `src/`'s 201 files |

- **The codec is pure Rust.** No compress or decompress path calls ISA-L, libdeflate or zlib-ng.
  They sit behind non-default features (`ffi-oracle`, `isal-compression`, `ffi-anchor`,
  `oracle`) and in tests.
- **Three C call paths remain in the default build:**
  - **rpmalloc.** `pure-rust-inflate` turns on `rpmalloc-caches`, which turns on
    `arena-allocator`. Then every parallel-decode chunk buffer (`rpmalloc_alloc::types::{U8, U16}`)
    allocates through `rpmalloc_sys`, as `decompress/parallel/rpmalloc_alloc.rs` shows. Without
    `arena-allocator`, the same types are plain `std::vec::Vec`.
  - **zlib-ng, through flate2,** in `--analyze` only (`analyze.rs`). `libdeflater`,
    `libdeflate-sys` and `libz-ng-sys` are non-optional dependencies, so the default build
    compiles their C, though nothing calls it.
  - **libc's OS wrappers:** `signal`, `raise`, `_exit`, `writev`, `vmsplice`, `fcntl`, `madvise`,
    `sysconf`, `lseek`, `fchown` and `strerror`. Through crates: `mmap`, `sched_setaffinity` and
    `futimens`.

  The port replaces all three with Danger code: an allocator, gzippy's own inflate, and `std`
  system calls.
- **Language features:**
  - **Unsafe code:** 576 `unsafe` blocks, 332 `get_unchecked` and 88 unaligned loads and stores.
  - **Concurrency:** 108 atomic uses, 73 of them `Relaxed`; 19 `thread_local!` and 50
    `OnceLock`/`LazyLock`.
  - **Generics and macros:** 24 const generics, 13 `dyn` and 40 `macro_rules!`.
  - **One proc-macro derive:** `thiserror::Error`, in `error.rs`.
  - **Absent:** `union`, `repr(packed)`, `repr(C)` enums, `static mut`, `include_bytes!` and
    `#![feature]`.
- **Architecture-specific code** is about 710 non-blank lines (1.5%) on x86-64:
  - **Intrinsics:** SSE2, SSE4.1, AVX2, PCLMULQDQ and VPCLMULQDQ, under 6 `#[target_feature]`
    functions and 10 `is_x86_feature_detected!` checks.
  - **x86-64 `asm!`:** two sites.
    - The 301-instruction BMI2 Huffman fast loop (`decompress/parallel/asm_kernel.rs`), chosen
      at run time.
    - AVX2 copies in `decompress/simd_copy.rs`, compiled only when `avx2` is a compile-time
      target feature.
  - **AArch64:** NEON, CRC32 and PMULL, and `asm!` prefetches in `consume_first_decode.rs`,
    `ldx/matchfinder_common.rs` and `deflate/matchfinder/common.rs`.

  Every site has a portable fallback: measured, gzippy compiles and runs with `target_arch` mapped
  to one with none of them.
- **Unwinding is not needed for production.** The release profile is `panic = "abort"`. One
  `catch_unwind` exists, in `compress/deflate/parse/near_optimal.rs`, to keep a panicking flush
  from hanging its successors. Under `panic = "abort"`, rustc's build never catches there either,
  and Rattle accepts the call with the same meaning.

## What compiles

**measured.** Nothing in gzippy ran: no build script, no Cargo and no proc macro. Crates compile
in dependency order with the steps of `scripts/corpus/run.py`.

**As shipped, none of gzippy compiles.** 2 of its 17 dependency crates do: `cfg-if` and
`crc32fast`, which falls back to its table since no `target_feature` holds. The others stop at:

| Crate | First cause |
|---|---|
| `libc` | `#![crate_name]` is an unknown attribute |
| `memchr` | `union` |
| `anyhow` (unused) | `type Target = dyn Error`, which is unsized |
| `thiserror` | a proc macro |
| `allocator-api2` | `core::alloc::GlobalAlloc` is missing |
| `same-file`, and so `walkdir` | a bare 2015 trait object, `Box<error::Error + Send + Sync>` |
| `libdeflate-sys` | an `extern "C"` block that isn't `unsafe extern` |
| `memmap2`, `num_cpus`, `filetime`, `core_affinity`, `rpmalloc-sys`, `libz-ng-sys`, `flate2`, `libdeflater` | a dependency above |

**The port tree.** gzippy's library and binary compile on Rattle dev, Rattle O3 and LLVM, and run
correctly, once the tree changes as follows. 98.5% of the production code (47,609 of 48,319
lines) is unchanged. The rest is the architecture-specific code.

- **Build-script cfgs.** `parallel_sm`, `pure_inflate_decode` and `asm_kernel` become features at
  their 379 sites. Without `parallel_sm` there is no decode path.
- **Architecture-specific code.** `target_arch` conditions select the portable fallbacks (190
  lines). The 6 `#[target_feature]` attributes go, and `asm-kernel` is off.
- **About 60 hand-edited lines at 15 sites:**
  - The allocator's `NonNull<[u8]>` becomes a thin pointer, as do `NonNull::slice_from_raw_parts`
    and `*const dyn Any` (`rpmalloc_alloc.rs`, `fd_vectored_write.rs`). Rattle has no unsized
    types.
  - Rattle's `LocalKey<T, D>` has a per-key `D` whose trait is private to `std`. So
    `&'static LocalKey<RefCell<Vec<u32>>>` parameters become a choice between the two keys
    (`deflate/parse/fast.rs`).
  - `Box<[T]>` to `Box<[T; N]>`, through `try_into` or `Box::from_raw`, becomes a copy
    (`combined_lut.rs`, `packed_lut.rs`, `ht_matchfinder.rs`, `width_ring.rs`).
  - Two static asserts on const generics are deleted (`huffman_short_bits_cached.rs`,
    `huffman_symbols_per_length.rs`).
  - `io::Error::last_os_error` is replaced (`fd_vectored_write.rs`).
  - The signal handler becomes a thread that takes SIGINT, SIGTERM and SIGHUP from
    `std::signal::Signals`, removes the partial output and exits with 128 plus the signal's
    number (`main.rs`). A shell sees the same status, but `waitpid` sees an exit and not a death
    by the signal, since the back end's theorem has no run that ends by the program's own signal.
  - The `thiserror` derive becomes four hand-written impls (`error.rs`).
- **Dependencies become stub crates** with the API gzippy uses, written against Danger's `std`:
  - `Mmap` reads the file. On silesia, a Cargo build that reads instead of mapping takes 9% longer
    to decompress at `-p1`, 20% at `-p4`, and 31% longer to compress at `-1 -p4`;
  - `writev` writes each slice;
  - rpmalloc is the `std` allocator, with a size header;
  - `num_cpus` is `available_parallelism`.

  The same tree and stubs build under `rustc`, so a speed comparison is of compilers on one
  source.

**Correctness.** The test file is silesia.tar, 211,968,000 bytes.
- **Decompression:** `-d -p1` and `-d -p4` of a `gzip -6` file restore it byte for byte on all
  four builds: Rattle dev, Rattle O3, LLVM and rustc.
- **Compression:** `-1 -p4` and `-6 -p4` give byte-identical archives on all four, of 71,245,752
  and 66,966,336 bytes, which `gzip -d` restores.

**Compile time** for the whole program, `std` included:

| Back end | Time |
|---|---|
| Rattle dev | 1 s |
| Rattle O3 | 3 s |
| LLVM | 50 s, almost all `clang -O3` |
| rustc, fat LTO | 26 s |

**Speed: a smoke test, not a gate.**
- **Setup:** the same source and stubs, `x86-64-v3`, release builds: overflow wraps, and the
  library is built without debug assertions.
- **The measurement is rough:** 5 interleaved rounds on the efficiency cores under `light`, with
  the host at load 22.
- **What the stubs change:** they change the I/O, since the whole input is read and the output
  written slice by slice.

Medians, in seconds:

| Workload | `rustc -O` | Rattle O3 | LLVM |
|---|---|---|---|
| decompress `-p1` | 0.606 | 0.608 | 0.725 |
| decompress `-p4` | 0.456 | 0.394 | 0.513 |
| compress `-1 -p4` | 0.855 | 0.812 | 1.050 |
| compress `-6 -p4` | 2.032 | 2.149 | 2.243 |

LLVM trailed `rustc -O` in all four rows, by 12 to 23%. On most of
[llvm-backend.md](llvm-backend.md)'s benchmarks it leads. Before anyone acts on a direction, take
it again:

1. Use `scripts/bench-quiet.sh` on the performance cores, 11 rounds.
2. Time the decode with I/O excluded.
3. Profile the LLVM build against rustc's.

The suspects for the gap:
- the slice iterator's missing `inbounds`;
- `read_unaligned` and `copy_nonoverlapping` in the fast loops;
- bounds checks that rustc's `get_unchecked` paths avoid;
- closures with no `noalias`.

## What Danger must add, for production

The table is ranked by how much of gzippy's production build each need unblocks, then by cost.
Tiers and estimates are [rust-reach.md](rust-reach.md)'s where it has the row, and "new" where
nothing in this repo plans the work yet.

| # | Need | Effort | Unblocks in gzippy | Planned? |
|---|---|---|---|---|
| 1 | **Resolved.** Early `mir-llvm` builds lost declarations added after the module header was written. The current port links `@rattle_input_bounds` from `std::env` directly. | done | gzippy builds and runs without editing the generated IR | verified with the portable and x86-64 trees |
| 2 | **Release speed on `mir-llvm` for gzippy's hot loops:** inflate's fast loop, Huffman decode, match copy, the LZ77 match finders, the bit writer. Measure on `bench-quiet.sh`, profile, fix. | medium to large | the release-speed rule, for every milestone | in part: `inbounds` waits on the proof in [llvm-backend.md](llvm-backend.md), Next 1, planned in [proof-track.md](proof-track.md) |
| 3 | **Verdicts on gzippy's `unsafe` kernels.** Unchecked indexing, unaligned reads and raw-pointer loops need loop invariants proved by hand ([BY_HAND](../rattle/rattle/docs/BY_HAND.md)). Where no proof keeps the speed, the build ships `--unproved`, with [power.md](power.md)'s caveat. | large | a verdict on any release build; until then, M1 to M5 ship unproved | new for gzippy; the mechanism is Rattle's |
| 4 | **Tree Borrows conformance of that code.** The LLVM path emits `noalias`, which assumes it, and only differential tests check it ([llvm-backend.md](llvm-backend.md), "The price"). Run gzippy's kernels under Miri with `-Zmiri-tree-borrows` before porting them. Run each `--lib` test alone with a time cap, as the run on CT 222 does, so one slow test can't hide the rest. A test that calls an oracle (zlib-ng, libdeflate) stops at that FFI call, and Miri doesn't run `asm!` or file mappings, so a kernel is covered only by a test without them. | medium | soundness of every LLVM release build | in part: the proof-track item in [llvm-backend.md](llvm-backend.md) |
| 5 | **Replacements for the crates gzippy calls:** `memchr`'s `memmem`, `memmap2`, `num_cpus`, `core_affinity`, `filetime`, `walkdir`, `libc`, `rpmalloc-sys` and `allocator-api2`. The [`danger` branch of gzippy](https://github.com/JackDanger/gzippy/tree/danger) holds them under `danger/crates`, as Danger crates covering only what gzippy calls. Its `danger/scripts/diff.sh` builds one driver against the real crate with rustc and against the replacement with Rattle, and compares the two outputs. Mapping and pinning wait on #6. | done for what gzippy calls; vendoring the rest is planned | 100% of the build graph; `flate2` stays a stub, reached only by `--analyze` | yes: rust-reach's Cargo dependencies (5 days) and `union` (4 days) |
| 6 | **System calls missing from `std::os::linux`:** `mmap` and `madvise`, `sched_setaffinity`, `rt_sigaction` with a restorer, `kill` or `tgkill`, `writev`, `vmsplice` and a public `close`. A user crate can't add one, because `#[system_call]` is allowed only in the library. Each needs an entry in `generate-linux.sh`, the runtime's call table and `mir-llvm`'s `system_calls.rs`. | medium | Until then, the `danger` branch copies the input instead of mapping it, can't pin a thread, can't remove a partial output on SIGINT, and runs `writev` and `vmsplice` as a series of writes. `fchown`, `lseek`, `fcntl(F_GETPIPE_SZ)`, `sched_getaffinity` and `pipe` are already there. | new; rust-reach's std-gap row names none of them, and Rattle's [GUIDE](../rattle/rattle/docs/GUIDE.md#what-is-missing) lists `mmap` as missing |
| 7 | **An allocator interface with thin pointers** (`allocate` returning `NonNull<u8>` and a length), and `GlobalAlloc` in `core::alloc`. The port rewrites gzippy's rpmalloc arena and slab in Danger. | medium | the decode buffer pool; 16 sites refused for unsized pointers | in part: `GlobalAlloc` is in rust-reach's std gap (10 days), and `NonNull<[T]>` in its unsized types (20 days), which a thin API avoids |
| 8 | **`core::arch` intrinsics, `#[target_feature]` and runtime detection,** lowered only by LLVM | small | 710 lines: PCLMUL CRC32, AVX2 match copy, marker narrowing, `lz_extend` | yes: rust-reach's small tier, 5 days and 1 day |
| 9 | **`Simd<T, N>` lowered to LLVM vectors,** not lane by lane | medium | a portable, provable route for the same kernels as #8, if they are rewritten on `std::simd` | new; [llvm-backend.md](llvm-backend.md) says vector operations "compile lane by lane as scalar code" |
| 10 | **`asm!`,** for the BMI2 kernel, `simd_copy.rs` and AArch64's prefetches; or a verified `asm fn` | small for `asm!`; large for a verified kernel | 3 kernels with portable fallbacks | yes: rust-reach's small tier (3 days); `asm fn` is Rattle's ([syntax-v3.md](syntax-v3.md), the ledger) |
| 11 | **Small `std` shape gaps:** a public way to be generic over `thread_local!` keys, and `Box<[T; N]>: TryFrom<Box<[T]>>` | small | the encoder's per-thread table pools, and 4 table constructors | new |
| 12 | **AArch64 speed and verdicts.** `Relaxed` lowers to `ldar` or `ldapr` (73 sites), there is no verdict, and there is no hardware to time on. | large | M5 on AArch64 | yes: [llvm-backend.md](llvm-backend.md), Next 5 and 7; [power.md](power.md) |

**Not needed for production:**
- unwinding;
- proc macros (four impls by hand);
- `repr(C)` enums, `static mut`, `include_bytes!` and `repr(packed)`;
- constants that use a const generic (two static asserts gzippy can drop);
- an `extern "C"` path.

**Build-script cfgs need no compiler work** for a port. gzippy's three cfgs become features in
Danger's source, or `variant`s in a `.dg` file ([syntax-v3.md](syntax-v3.md)). For gzippy built
unchanged as Rust, rust-reach's build-scripts row keeps `cargo:rustc-cfg` lines at vendor time.

## What the checker needs, for gzippy's concurrency

The properties in the next section are checked on extracted kernels with the codec made opaque,
not on the 30,000-line decoder. The explorer's largest runs reach about 300,000 states in four
minutes ([explorer.md](explorer.md)). Ranked:

| # | Need | Effort | Planned? |
|---|---|---|---|
| C1 | `std::sync::mpsc`, `Condvar` and `thread::scope` in the explorer's runs, with `--opaque` for the codec, and a memory budget per run | medium | in part: the explorer runs Rust-dialect `main`s today ([explorer.md](explorer.md)) |
| C2 | Naming `thread::scope` threads in a property | medium | yes: [syntax-v3.md](syntax-v3.md), limit 8 |
| C3 | Bounded mailboxes whose `send` blocks, for `sync_channel` and the writer's bounded queue | medium | reserved: [syntax-v3.md](syntax-v3.md), limit 7 |
| C4 | A thread count chosen at run time, as gzippy's pool sizes itself; the model fixes it per run | small in the model; open in the native process sets | new |

## Where Danger can beat Rust

gzippy's concurrency is hand-built:
- spin-waiting slots;
- `UnsafeCell` chunks shared under `unsafe impl Sync`;
- a pool that hands buffers between threads.

Its tests show outputs agree, not that every interleaving does. These properties are worth
stating as Danger `invariant`s and `property`s, on kernels of a few blocks and two or three
workers.

**Parallel compression** (`infra/scheduler.rs`, `compress/pipelined.rs`):

- **Unique claim:** each block index is compressed by exactly one worker
  (`next_block.fetch_add`).
- **No torn slot:**
  - The writer reads `BlockSlot[i]` only after `ready[i]` is stored with `Release`.
  - No worker writes slot `i` again until `blocks_written > i`.

  That is what `unsafe impl Sync` asserts without proof. As a `shared` slot whose ownership
  passes with the flag, it is checked.
- **Bounded ring:** blocks in flight never exceed the ring's size, so memory is bounded
  (`wait_for_ring_space`).
- **Refinement:**
  - The bytes written equal the sequential encoder's on the same block grid, in index order, each
    block once.
  - The trailer's CRC equals `crc32` of the input. That rests on `crc32_combine`, a good first
    AnTT lemma.
- **Liveness:**
  - If no worker fails, every block is written and the trailer follows. The writer waits on the
    oldest block while workers wait for ring space, so the ring must always hold the oldest
    unwritten block.
  - A cancel leads to every thread exiting.

**Parallel decompression** (`decompress/parallel/`):

- **Speculation is sound:** a chunk's speculative output is used only if its start bit equals the
  confirmed end of the chunk before it. Otherwise the chunk is decoded again.
- **Markers resolve:** no marker, a `u16` of 32,768 or more, reaches the writer. Each one is
  replaced from the window that ends where its chunk starts.
- **Windows are published before use:**
  - `WindowMap` holds the window for offset `x` before any `apply_window(x)` task reads it.
  - An overwrite, which `window_map.rs` allows on purpose as rapidgzip does, carries the same
    bytes.
- **Disjoint post-processing:** tasks on one `SharedChunkData` write disjoint ranges, and the
  writer reads a chunk only after all its tasks finish. This is another `unsafe impl Sync` that
  becomes a checked claim.
- **Buffers have one owner:** a pool buffer is held by the pool or by one chunk, never both. With
  Danger's linear types this is a type rule, not a test.
- **Refinement:** the output equals sequential inflate's, and the trailer's CRC and ISIZE are
  checked against it.
- **Liveness:**
  - Every chunk is eventually written, and decoding again after failed speculation terminates.
  - No deadlock among the bounded writer channel, the buffer pool, prefetch and the thread pool's
    `sync_channel(1)` futures. Pool exhaustion while every buffer waits on the writer is the case
    to look for.

**The thread pool** (`decompress/parallel/thread_pool.rs`) dispatches by strict priority.
- **Safety:** every submitted task runs once, and its future is fulfilled once.
- **Liveness:** a low-priority prefetch task submitted while the consumer waits is eventually
  run, or the property states why it need not be.

## Oracles and tests, ranked apart

gzippy compares its codec against ISA-L, libdeflate, zlib-ng, miniz and zopfli. None of that is
on the release path. There are two ways to keep it:

- **Compare against reference binaries.** Run the oracles as processes on the same inputs and
  compare bytes or round trips. Pin each binary by version and hash, built from gzippy's
  vendored, patched sources (`vendor/`, `packaging/isal-patches`), not a distribution's `gzip`.
  - The cost: nothing from Danger beyond what the CLI already needs, and the oracles build with
    their own toolchains.
  - gzippy's per-block `ffi-anchor` grid can be built this way too: a C harness that writes
    block boundaries to a file for the Danger test to read.
  - **This is the simpler way, and it is enough for every oracle gzippy has.**
- **Call them in process through `extern "C"`** in test-only code. That needs:
  - `mir-llvm`'s C-ABI path ([llvm-backend.md](llvm-backend.md), Next 4), which doesn't exist;
  - a libc for the C code, which the freestanding static runtime lacks;
  - `unsafe extern` blocks, or 2021's plain ones;
  - unproved test binaries.

| # | Test need | Effort | Planned? |
|---|---|---|---|
| T1 | A differential harness: the Danger build against the pinned oracle binaries, on silesia, gzippy's `test_data` and its fuzz corpora | small | new |
| T2 | `danger test` running gzippy's `#[test]`s; `tempfile`, `proptest` and `assert_cmd` need replacements or vendoring | medium | in part: rust-reach's Cargo dependencies and procedural macros |
| T3 | In-process `extern "C"` oracles, only if some oracle needs internal state that a file can't carry | large | yes: [llvm-backend.md](llvm-backend.md), Next 4 |

## Port order

**M0, the port tree.**
- **What it is:** the tree described in "What compiles", generated on gzippy's
  [`danger` branch](https://github.com/JackDanger/gzippy/tree/danger) by `danger/scripts/port.py`.
  The hand edits live in `src/` behind a `danger` feature, which Cargo builds never enable.
  `danger/scripts` builds the tree with rustc, Rattle O3 and LLVM, and checks every output
  against gzippy's own build.
- **What it gives:** every later milestone keeps it green. Its `rustc -O` build is the speed
  baseline for M1 to M4.
- **Needs:** #1.

**M1, single-threaded decompression in pure Danger.**
- **Scope:** `gzippy -d -p1` on single-member gzip.
  - The code: the parallel-SM decoder at one thread in contig mode, the inflate fast loop,
    Huffman tables, CRC32, and the gzip header and trailer.
  - I/O: input from a file or stdin, output to stdout.
  - No dependency crates, and no rpmalloc: gzippy's std-allocator configuration.
- **Needs:** #2 for speed, #5's replacements for correctness, and #6's `mmap` to read the input
  without a copy. The branch's `danger/scripts/m1-gate.sh` is the byte gate. It builds each case from
  gzippy's corpus with gzip and with gzippy, adds damaged streams, and compares stdout, the exit
  status, stderr, and the `-k` file with its mtime and mode against gzippy built by Cargo.
- **Gate:**
  - Output byte for byte equal to gzippy's, on silesia and gzippy's `test_data`.
  - The LLVM release build no slower, on `bench-quiet.sh`, than `rustc -O` on gzippy's own
    arch-less source: M0's tree, with its `get_unchecked` and unaligned reads kept. Speed is
    gated first.
  - The gap to gzippy's own release build, with SIMD and `asm!`, stated beside it.
- **Verdict:** a loop that no verdict can cover without losing speed ships unproved (#3).

**M2, parallel decompression.**
- **Scope:** the chunk pipeline, the thread pool, the window map and the writer.
- **Needs:** #6 (`writev`), #7 for the buffer pool, and C1 and C3 for the checks.
- **Gate:** M1's, at `-p4` and `-p16`.
- **Checks:** the decompression properties, on extracted kernels.

**M3, compression.**
- **Scope:**
  - levels 1 to 9 (`compress/ldx`, `deflate/parse/fast.rs`);
  - the parallel scheduler as Danger processes, with its properties checked and
    `crc32_combine` proved.
- **Needs:** #11, and C2 or a rewrite of the scheduler's `thread::scope` as processes.
- **Gate** (per Jack, 2026-12-20). Byte identity with the Cargo build is not required.
  - **Correct:** at levels 0 to 12 and at `-p1`, `-p4` and `-p16`, every output passes `gzip -t`
    and decodes back to the exact input through libdeflate and through gzippy.
  - **Ratio:** each file is at most 0.1% larger than the Cargo build's output. Report the size
    at every level.
  - **Speed:** throughput at least the Cargo build's, at every level and thread count, measured
    on quiet cores.
  - The branch's `danger/scripts/m3-gate.sh` checks correctness and ratio.
- **Where Danger can do better, take it.** Use proved bounds, aliasing and verdicts to drop
  checks the Rust build pays for. Restructure hot loops where the borrow and model guarantees
  allow it. Record each such win here, with its measured effect.
  - **Checks are not where the time goes.** Branches that can only lead to a panic are 0%, 0.13%
    and 0.07% of the rustc build's hot compression instructions at levels 1, 6 and 9. `fast.rs`
    and `ldx` already read through raw pointers. Proving them away gains less than the run-to-run
    noise.
- **What the LLVM build must fix first.** Profile both builds with callgrind, because the build
  host allows no `perf`. The arch-less rustc build compresses as fast as the Cargo build, so the
  whole compression gap is in `mir-llvm`'s output.
  - **`#[inline]` and `#[inline(always)]` are dropped.** `mir-llvm` gives every function the same
    attributes, `nounwind` and `probe-stack` (`src/emit.rs`). `hc_matchfinder_longest_match`,
    `emit_backref_ring` and `HuffmanCodingShortBitsCached::decode` stay out of line, and pay
    their prologues and spills on every call.
  - **References carry no `nonnull`, `dereferenceable` or `noalias`.** Slice loops test the
    pointer for null on every pass. That second exit stops `matchfinder_rebase`'s branchless
    `iter_mut()` loop from vectorizing, and leaves two bounds checks on one 8-byte read in
    `memmem::find`.
  - **No runtime CPU dispatch.** crc32fast's `pclmulqdq` path compiles out, and its table path
    costs about as much as the whole `-p1` decode gap.

**M4, the rest of the CLI.**
- **Scope:** gzip-compatible flags, file metadata and ownership, signals, `-r`, multi-member,
  BGZF, zopfli levels, and `--analyze` on gzippy's own inflate.
- **Needs:** the rest of #5 and #6.

**M5, gzippy's own speed.**
- **Scope:** the SIMD and `asm!` paths on x86-64, through #8, #9 and #10.
- **Gate:** moves from M0's `rustc -O` build to gzippy's own release build.
- **AArch64** follows once #12 gives it hardware to be gated on.

### Sharing one decision with the local checker

A model can call ordinary Rust from the same file that Cargo compiles. In
both the model and the application, write `#[path = "priority.dg"] mod policy;`
and call `policy::first()`. Use a relative path to a regular `.rs` or `.dg` file
inside the model's directory. Keep this helper self-contained and put the
shared operations in the model's `proc` blocks. The local checker treats a
helper call as ordinary computation within a step.

Danger embeds the helper in the native program and in the checker each time
it generates them. Editing the helper changes the next check. A missing file
is an error even if an older checker is cached. For code that needs Cargo
dependencies or scheduling points inside functions, use the in-crate MIR
explorer.
