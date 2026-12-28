# Rattle on native arm64 macOS

A fork of [anthropics/rattle](https://github.com/anthropics/rattle) (Apache 2.0) that ports Rattle
to Apple Silicon Macs: arm64, Mach-O, macOS. No Docker, no Rosetta, no VM. Development branch `arm64-macos`.

Upstream Rattle builds and runs only on x86-64 Linux. On this branch, **Rattle compiles itself on a
Mac into a native arm64 compiler, and that compiler reproduces itself exactly.**

## Results (2026-12-19)

| What | Measured | Where |
|---|---|---|
| [Full CLI fixed point](../tools/release/CHECK-FIXPOINT.md#local-result) | Stages 2 and 3 matched locally across all 210 crates, linked object and signed CLI | 2026-12-21 |
| Bootstrap fixpoint | stage 1b = stage 2 = stage 3, byte for byte: 174 crate outputs, the linked object and the signed executable (`ed04ae30…d891`) | `tools/arm64-port/W8.1` |
| Host independence | stage 1b, cross-built on x86-64 Linux, equals stage 2, built natively on the Mac | `W8.1` |
| Diverse double-compiling | the arm64-emitting compiler built by stage0 (the AnTT reference) and by Rattle: 174 of 174 outputs identical | `W8.4` |
| Self-build time | 58 crates, 174 steps, natively in 13-16 min on an M3 Pro, under 0.7 GB | `W8.1` |
| Against the reference route | stage0, the reference route, needed about 4 h and 8.7 GB to build the 76-crate stage 1 | `W6.1`, M2 |
| The full toolchain | all 209 crates of the full `rattle` (prover, O3 and quick generators) build on the Mac; 210 against the arm64 assembler | `W9.1` |
| Programs | `std` programs run natively (`hello std`); a ladder test program builds in 7-9 s | `W8.5`, `W8.2` |
| Prebuilt | release [`stage1b-arm64-macos-2026-12-19`](https://github.com/punnerud/rattle-mpe/releases/tag/stage1b-arm64-macos-2026-12-19), sha256-checked | |

## Current scope (2026-12-22)

The [native CLI](../tools/release/GETTING-STARTED.md) builds and runs on Apple Silicon.
The baseline generator emits ARM64; a verdict with `-O3` takes each function from O3, from Quick, or from the
baseline. The prover checks MIR, including core and std.
A proved build relies on the ARM64 backend, linker and Darwin shim. The
[experimental validator](../tools/arm64-port/M7-validate/) additionally
compares supported functions in the signed executable with MIR. It can
check a direct call from the entry function through both returns, including
the two stack checks. With [`--validate-typed`](../tools/arm64-port/M7-validate/#native-mir-check)
it also uses Rattle's generated parser and compares the verdict with
the proof units retained by the build. A general end-to-end proof remains open.
Unproved programs can use [Darwin std](MACOS-STD.md) directly.

## Using the macOS port

Development happens on `arm64-macos`, the default branch. Tested changes also land on `main`.
The [native release](https://github.com/punnerud/rattle-mpe/releases/tag/rattle-native-aarch64-macos-2026-12-22b)
includes an installer and a prebuilt standard library. The executable uses only libSystem and libiconv.
The bootstrap compiler and the full CLI produce the same bytes for `library/core`.

- **Build and prove a program.** Follow the [Mac guide](../tools/release/GETTING-STARTED.md).
  The native proof driver checks the program and library without Bazel. The build wrapper’s
  `--prove` option builds the executable from the checked code.
- **Choose a backend.** Use `--baseline` for ordinary builds. Its code is written by the encoder that
  [`compiler/backend/arm64`](../compiler/backend/arm64/README.md) proves. For experimental
  development builds, use Quick with a compiler built with `--proved-quick`. Its words come from a proved encoder too, and a
  function that has a form without such words gets the baseline's code. [What isn't proved](../compiler/backend/arm64/README.md#what-quick-leaves-out)
  is how its functions become a program. A compiler built with `--quick-arm64` has the older encoder, without a proof, for both.
- **Use existing code.** The [Mac build wrapper](../tools/rattle-mac/build.sh) accepts Rust
  crates and C files. [rattle-build](../tools/cargo/rattle-build) integrates Rattle with Cargo.
  [Darwin std](MACOS-STD.md) covers files, I/O, time, threads, sockets, processes and signals.

### What the build checks establish

Rattle built the downloadable compiler. The reference implementation produced the first
bootstrap compiler. The native linker can write a signed Mach-O executable without invoking
`cc`, `ld` or `codesign`. A compiler linked that way reproduced itself byte for byte.
A local type check of a 1,700-line crate took about two seconds.

The [x86-64 prover workflow](../../.github/workflows/stage2-x86.yml) separately checks the CLI
built on a Mac for Linux. It exercises proof steps, verdicts and counterexamples for invalid
contracts. The Apple Silicon proof boundary is described above.

### Known limits

- **Values of over 256 MiB to or from C.** On arm64, a call to or from C is refused at link time if its arguments and
  result need over 256 MiB on either stack (1 GiB with `--quick-arm64`): "a value that `NAME` passes to or from foreign code is too large". Upstream's
  x86-64 code takes values of over 2 GiB. Its test `tests/ffi/large_values` is kept and
  [listed as an expected refusal](../tools/arm64-port/upstream-tests/COUNTS.md).

### Design notes

- [Live migration](HOTSWAP.md) explores moving state gradually between running versions
  with reversible [rRETL](https://github.com/punnerud/mpedb) transformations. It also discusses
  [migrating existing programs and combining services](HOTSWAP.md#10-beyond-one-program).
- [Parallel development with agents](PARALLEL-AGENTS.md) proposes agreeing on signatures
  and contracts before implementing functions independently. Related research includes
  [rretl-llm](https://github.com/punnerud/rretl-llm) and [RFS](https://arxiv.org/abs/2612.00568).

## One build for Apple M1 and newer

One version of the port runs on every Apple Silicon Mac. Its baseline is **Apple M1**: ARMv8.4-A
plus the ARMv8.5 parts that M1 has (no BTI), FP and AdvSIMD (128-bit NEON), LSE, LSE2, LRCPC,
LRCPC2, FlagM, FlagM2, DotProd, RDM, FP16, FHM, FCMA, JSCVT, FRINTTS, CRC32 and the AES, PMULL and
SHA1/2/3/512 crypto extensions. That is LLVM's and Apple clang's `apple-m1`.

The rules:
- **Nothing outside that set.** No code that Rattle writes, and no C that it links, uses an
  instruction outside it: no SVE or SVE2, no SME, BF16, I8MM, BTI, MTE, WFxT, CSSC, and nothing that
  only M2 or later have.
- **Enforced in two places.**
  - The A64 encoders can only produce M1 encodings (the audit in tools/arm64-port/M1PLUS/README.md, 1.2). A new
    encoder function must name its feature in its doc comment, and it must be in the set.
  - `tools/arm64-port/M1PLUS/isa-check.py` checks the code ranges of the compiler and of every
    program built in CI. The `arm64-m1` workflow runs the compiler and those programs on GitHub's
    M1 runners.
- **The C half** (`runtime/darwin/shim.c`, `threads.c`) is compiled for `apple-m1`. That is clang's
  default for `-arch arm64`, and it should be pinned with `-mcpu=apple-m1`.
- **The deployment target** stays macOS 13 (`MACOSX_DEPLOYMENT_TARGET=13.0`).

**Faster paths for newer chips.**
- **Now: none.** There is one code path. No per-chip build, `--processor` value or fat binary.
- **Later, only by runtime detection, and only with an overwhelming, measured gain.** That means a
  whole-kernel gain that M1's NEON cannot reach, measured on real programs (section 4 of
  tools/arm64-port/M1PLUS/README.md).
- **How such a path is built.**
  - The M1 path stays, and it is the reference. The fast path is chosen at run time from
    `sysctlbyname("hw.optional.arm.FEAT_...")`, read once at start-up into a static.
  - It is never chosen by build flags, by the chip's name, or by `hw.cpufamily`.
  - It follows the pattern of x86's `asm fn` with `--processor`: the function's body is the M1
    path, and the machine code is the fast one. The choice is made at run time, not at build time.
  - Both paths must give bit-identical results. Tests run both on the same inputs: the M1 path on
    every runner, the fast path where the feature exists.
  - Streaming-mode code (SME) must also be a leaf region entered and left by the runtime
    (`smstart`/`smstop`). It must save and restore what the AAPCS64 SME rules require, and no
    NEON may run inside it.
- **A path that cannot be tested on an M1 runner** (all of them, today) needs a runner with that chip
  before it is merged. This is the cost that the gain has to beat.

## How

- **Stage 0/1 on the Mac.** AnTT, the proof checker in Rust, builds natively. The bootstrap runs
  the reference compiler in AnTT, so a new AnTT backend for A64 and Mach-O
  (`rattle/bootstrap/backend-a64`) lets stage 1 produce native programs without any x86 machine.
- **The compiler's own backend.** All three code generators (baseline, quick, O3) emit through one
  x86-shaped instruction layer (`compiler/backend/x86/assembler`). An A64 assembler with the same
  API (`compiler/backend/arm64/assembler`) lowers each instruction to A64, so the generators can stay
  as they are at first. Flags are tracked to match x86 semantics.
- **The OS.** Rattle's standard library makes Linux system calls. A C shim
  (`compiler/backend/runtime/darwin/shim.c`) answers them over libSystem with Linux numbers, flags,
  errno values and struct layouts, so `std` stays unchanged for now.
- **Linking.** Rattle writes Mach-O relocatable objects, and Apple's `ld` links them with libSystem
  and signs the result.

## Status

| Part | State |
|---|---|
| AnTT on macOS | builds and runs natively; its cache reads the build id from Mach-O LC_UUID |
| Bootstrap scripts (`rattle/bootstrap/mac-env.sh`, `stage0-cache.sh`) | stage0 runs on the Mac with the native AnTT: core plus a tiny app in 7 min, 55 s on a cached base (x86 output so far) |
| `rattle/bootstrap/backend-a64` | **M1 reached**: stage0 compiles Rattle programs on the Mac to signed arm64 Mach-O that run natively (exit code, a 9-argument call and recursion, hello through a system call). Floats and atomics done (202 harness cases). `std` programs run natively: `println!`, a `Vec`, an exit code |
| Linux-over-libSystem shim | 223 numbers in shim.h. See compiler/backend/runtime/darwin/tests for runtime coverage |
| Target `aarch64-macos`, `arm64_encode`, arm64 relocations, Mach-O object writer | done: compiled by the native compiler and used by every arm64 build here; tested against clang and ld; Mach-O fixes for recipe relocations (W6.1, W8.4) |
| A64 assembler for the compiler (x86-shaped API, `compiler/backend/arm64/assembler`) | done: the compiler's own arm64 code comes from it; its C reference passes 216k checks and the x86-shaped lowering 440k sequences against an x86 model in a JIT; the table runtime keeps a virtual x86 stack on A64 (W8.5) |
| `rattle/tools/x86-oracle` | expected x86 results and flags from the formal x86 model in AnTT: 4,465 vectors, about 30,000 cases a minute |
| `rattle/tools/arm64-ladder` | 1,403 of Rattle's test programs ordered as a ladder, with a runner that builds, runs and compares them |

## Milestones

| | Goal | Estimate |
|---|---|---|
| M1 | a tiny Rattle program compiled on the Mac by stage0 with `BACKEND=backend-a64` runs natively: exit 42, then hello | **done** (2026-12-18) |
| M2 | the whole stage-1 compiler runs natively; `std` programs through the shim | **done** (2026-12-19): stage0 built all 76 crates of stage 1 into a native arm64 executable in 4 h (8.7 GB peak); it compiles `core` and an app and links them (x86 output until M3). 19 of 23 `std` ladder programs pass natively |
| M3 | the compiler targets `aarch64-macos` (baseline code); stage 1 emits arm64 and rebuilds itself | **done** (2026-12-19): the arm64-emitting compiler, built by Rattle alone (W8.4/W8.5: the native stage 1 built it as an x86-64 program, which compiled it for arm64), rebuilds itself natively to a byte-for-byte fixpoint, stage 1b = stage 2 = stage 3 (`tools/arm64-port/W8.1`); release `stage1b-arm64-macos-2026-12-19` |
| M4 | native full CLI and proof driver | Native CLI runs with AnTT. The 210-crate build, proof driver and baseline executable work. Keep the full CLI reproducibility test separate from the M3 bootstrap fixpoint. |
| M5 | quick ARM64 development builds | [Local comparisons passed](../tools/arm64-port/M5-quick/README.md#m5-checkpoint) with no reported fallback across the current fixtures. Quick remains experimental and opt-in. |
| M6 | optimized ARM64 code | [Native O3 and baseline comparisons passed](../tools/arm64-port/M6-native/#regression-checkpoint) on the opt-in compiler. Unsupported functions use baseline. O3 remains experimental. |
| M7 | ARM64 proofs | Partial. [Selected functions and direct calls](../tools/arm64-port/M7-validate/) have signed-image checks. See [proofs and remaining work](../tools/arm64-port/M7/). |

## Quick regression results

[Run 50776368138](https://github.com/punnerud/rattle-mpe/actions/runs/50776368138)
at `4ddea005f` passed nine small programs, the 17-crate assembler and the
eight-crate atomic comparison on both systems. Neither runner reported a fallback.
The installed Quick C consumer and direct O3 rejection tests were added later.

| Runner | Clean | Warm | Peak child RSS, clean / warm | Compiler bytes |
| --- | ---: | ---: | ---: | ---: |
| macOS 15 | 3462.4 s | 32.8 s | 4144.0 / 493.8 MiB | 116,777,912 |
| macOS 26 | 3383.0 s | 40.6 s | 4146.2 / 489.1 MiB | 116,777,848 |

Warm builds reuse cached results with unchanged sources in a fresh work directory.
RSS is the largest individual child measurement. Concurrent processes can use more.

## When is the Mac port complete?

The native baseline compiler can already build itself and run programs on Apple Silicon.
Use three separate milestones when deciding what to ship. Keep the default backend
unchanged until a replacement passes the same functional tests.

### 1. Ship a tested Mac preview

- [x] Run the [Quick matrix](../../.github/workflows/arm64-quick.yml) on macOS 15 and 26.
  Compare behavior and fallback notes first. Record time, peak child RSS and size separately.
- [ ] Test the exact release archive from a fresh install with an empty compiler cache.
  Compile hello, a proved program, a Quick program calling C and the external C and Rust
  [library consumers](../tests/rattle-mac/library/check.sh). Verify the compiler and
  bundle hashes and test installation over the previous release in a disposable prefix.
- [ ] Verify each advertised command produces an ARM64 Mach-O file or clearly rejects
  unsupported flags. In particular, distinguish direct CLI `-O3` from the experimental
  LLVM path in `build.sh --o3`. Never accept Linux output for the Mac target.
- [ ] Publish the source revision, bootstrap digest, checksums, supported flags, tested
  macOS versions, known failures and instructions to reinstall the previous build.

### 2. Reach functional parity for the supported Mac toolchain

- [ ] Inventory the [upstream tests](../tests) at a pinned revision. Report each suite's
  passing, failing, skipped and unrun cases. Distinguish Linux-specific expectations
  from gaps on macOS. Compare outputs, errors and rejected contracts with the reference.
- [x] [Compare clean, incremental and watch builds](../tests/rattle-mac/development/) after adding, removing and renaming
  dependencies, changing a contract, changing flags and upgrading the compiler.
  Include paths with spaces and non-ASCII characters. Ensure a failed rebuild cannot
  be mistaken for a fresh executable or a successful proof.
- [ ] Exercise a clean machine with only documented prerequisites. Inspect Mach-O
  architecture, minimum system version, external libraries and signature. Check that
  installation and upgrades work without the developer's absolute paths or caches.

- [ ] Run the [Darwin comparison](../tests/rattle-mac/darwin/check.sh) and external
  library tests in CI. Extend socket coverage to data exchange and shutdown. Test
  process exit status, interrupted I/O, file permissions and thread cleanup.
- [ ] Exercise real multi-crate clients, C callbacks and Rust dependencies. Extend
  [static libraries](../tools/rattle-mac/README.md#standalone-arm64-static-library-for-c-and-rust)
  beyond one crate. Decide which packaging operations belong in `rattle link`.
- [ ] Compare baseline, Quick and each optimized route on the same real programs,
  including errors and traps. Rebuild the compiler with the candidate and rerun
  self-hosting and negative prover tests before promoting a new default.
- [ ] Test the minimum advertised macOS version and M1 hardware or narrow the
  compatibility claim. Keep a repeatable clean bootstrap and upgrade test for releases.

### 3. Close the machine-code proof gaps

- [ ] Follow a concrete verified MIR function through lowering, encoding, relocations,
  final linked bytes and execution. Record which steps still rely on tests.
- [ ] Generalize to control flow, memory, stack frames, callbacks, atomics and floating
  point. Cover both ordinary and fallback paths for each backend claimed as verified.
- [ ] Extend the [native Darwin fragment proofs](../tools/arm64-port/M7-darwin/README.md)
  to register saves, direct calls and linked targets. Specify the shim, loader, foreign
  code and OS assumptions. Start with read, write and close, including failures.

A stable developer release can retain an explicit trust boundary around machine code.
Only claim end-to-end verification for paths covered by a composed proof. Live updates
remain a separate experiment and are outside the Mac port's completion criteria.

## On a Mac

```sh
brew install bash coreutils findutils gnu-sed grep gawk
(cd antt && cargo build --release -p antt --target-dir ../rattle/build/cargo-mac)
cd rattle && source bootstrap/mac-env.sh   # GNU tools first on PATH, JOBS
```

A program on `core`, compiled by stage0 into a native arm64 executable:

```sh
cat > /tmp/t1.crates <<EOT
core $PWD/library/core/src/lib.rt
app /path/to/main.rt core
EOT
BACKEND=backend-a64 reference/stage0/stage0.sh --unproved /tmp/t1.crates t1
./t1; echo $?
```

The programs need macOS 13 or later on Apple silicon (mac-env.sh sets
`MACOSX_DEPLOYMENT_TARGET=13.0`). Building works with Xcode 16 (macOS 15) and Xcode 26; with
Xcode 16, `link.sh` falls back to `-ld_classic`, as its ld writes a broken `__PAGEZERO` for the
pinned segments. CI (`.github/workflows/arm64-macos.yml`) builds and runs on GitHub's arm64 Macs.

The first run takes about 7 minutes; with `bootstrap/stage0-cache.sh` and a cached base, about a
minute.

`tools/arm64-port/` has the reference tests and notes of each work package, and
`tools/arm64-ladder/run.sh` runs the test ladder against a compiler command.

Rattle is not security audited, and this port adds unverified code on top. Do not use it for
anything that matters; see the upstream README.
