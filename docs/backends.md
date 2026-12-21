# Back ends

The native program is one Rust file: the generated code, with `danger-rt`'s native runtime
spliced in as a module. rustc and the [Rattle fork](rattle-fork.md) compile that same file,
since Rattle reads `.rs` files as its Rust dialect:

```
./danger build examples/paxos.dg --backend rustc|rattle|rattle-o3|llvm [--target aarch64] [--variant NAME]...
./danger run   examples/paxos.dg --backend rattle-o3
scripts/backends.sh                   # every example on every back end, compared with rustc
scripts/backends.sh --rounds 11 --variant crossbeam_fix examples/mpmc_queue.dg    # with timings
```

| Back end | What compiles the file | Where |
|---|---|---|
| `rustc` | `rustc -O`, edition 2021 | here |
| `rattle` | `rattle build`, Rattle's own back end, unoptimized | the build host |
| `rattle-o3` | `rattle build -O3` | the build host |
| `llvm` | `rattle mir`, then the fork's `tools/mir-llvm`, `clang-19 -O3` and `lld`; x86-64 or AArch64 | the build host |

A `danger` installed from the x86-64 archive runs these back ends here, with the toolchain beside
it, and sets the paths below to that toolchain's. Without one, the Rattle back ends run on a build
host that has the fork's toolchain: `danger build` pipes a bash script to `DANGER_BUILD_HOST`, a
shell command that runs its standard input there, such as `ssh HOST bash -s`, and reads the
executable back from its standard output. On the host itself, set it to `bash -s`. The script runs
[scripts/rattle-build.sh](../scripts/rattle-build.sh), whose `--help` lists the paths it reads on the
host. Each defaults to a place under `DANGER_FORK_ROOT` (default `~/danger-fork`): a worktree of the
fork at `rattle`, with its compiler in `rattle/rattle/build/rattle` and its library in
`rattle/rattle/bazel-bin/library`, a copy of the fork's `tools/mir-llvm` at `mir-llvm`, and the
library that `tools/mir-llvm/library.sh` keeps, in debug and release modes, under `mir`.

`scripts/backends.sh` runs every build on the build host, AArch64 under `qemu-aarch64`, and
compares each one's exit status and sorted standard output with the rustc build's. All six
examples agree on all five builds. Two examples print what depends on the schedule, so the
script compares less there:
- **Paxos:** which value is chosen, and at which ballot. Each run's proposers must agree.
- **Epoch reclamation:** the newest version a reader saw before it finished.

**Timing.** `mpmc_queue.dg` with `crossbeam_fix`: 2 producers and 1 consumer move 4M items, 11
interleaved rounds, wall time from the program's own clock, on the build host (16 vCPUs, load
average about 6 from other work):

| Back end | Median (ms) | Min | Max | vs rustc |
|---|---|---|---|---|
| `rustc -O` | 545.1 | 489.5 | 591.5 | |
| Rattle dev | 568.3 | 531.8 | 610.0 | +4.3% |
| Rattle O3 | 559.9 | 490.4 | 597.0 | +2.7% |
| LLVM, x86-64 (`-march=x86-64-v3`) | 597.6 | 532.5 | 636.7 | +9.6% |
| LLVM, AArch64 under qemu | 584.2 | 426.1 | 624.8 | emulated; not a speed |

All four native builds are within 10% of rustc. As in
[docs/llvm-backend.md](llvm-backend.md#benchmark-the-f2-gate), the queue is bound by
contention, not code generation, so this does not rank the back ends. Rattle runs `relaxed` as
acquire and release, and so does the LLVM back end, which reads Rattle's MIR.

### Verdicts

A release build for x86-64 with `rattle`, `rattle-o3` or `llvm` carries a **verdict**: before it
links, Rattle proves the emitted file, runtime included, safe against its proved standard library.
With Rattle's back ends the executable is the one the verdict compiles; with `llvm` it is compiled
from the whole-program MIR the verdict wrote. A failed proof fails the build. An
unproved Rattle build has known type-checker holes through which safe code can corrupt memory
(Rattle's threat model, "Safe code can corrupt memory in an unproved build"); a verdict rules them
out. It says only that the program is safe, not that it is right: it may still panic or loop.

```
./danger build examples/mpmc_queue.dg --backend rattle-o3 --release    # with a verdict
./danger build examples/mpmc_queue.dg --backend llvm --release         # with a verdict
./danger build examples/mpmc_queue.dg --backend rattle --verdict       # a dev build with one
./danger build examples/mpmc_queue.dg --backend rattle-o3 --release --unproved
```

- **How:** [scripts/rattle-verdict.sh](../scripts/rattle-verdict.sh) runs Bazel's steps for a
  program, `bodies`, `theorem` and `verdict`, within 10 minutes under `DANGER_LIMIT`
  (default `timeout`): a verdict fits in 2 GB. A `.rs` file has no contracts; its `proofs/Lib.antt` only
  makes Rattle's `auto` the default tactic, which closes the range goals of the shifts that
  `--release` masks.
- **Against what:** [scripts/rattle-proof-kit.sh](../scripts/rattle-proof-kit.sh), run on the host
  after Bazel has proved the library, pins that compiler, the library's contracts and theorems
  and the checked logic in `DANGER_FORK_ROOT/proofs/<hash>`, as hard links to Bazel's outputs. A kit must
  prove a trivial program and refuse a read out of bounds before it becomes `current`. A release
  build is proved against `current-release`: the library that Bazel proved with the fork's
  `--//bazel:library_debug_assertions=false` (`rattle-proof-kit.sh --release-library`), so its
  `debug_assert!`s are gone as in a release library.
- **Cost:** 3 to 9 s of proof for each of the six examples and each of their 14 variants, and for
  `bench/word_frequency.rs` and `bench/generic_dispatch.rs`. Release builds, O3, 11 interleaved
  rounds on the build host at load 21, medians:

  | Program | `rustc -O` | verdict, debug library | verdict, release library |
  |---|---|---|---|
  | `mpmc_queue` (`crossbeam_fix`) | 535.8 ms | 478.5 ms | 501.2 ms |
  | `bench/word_frequency.rs` | 242.6 ms | 151.9 ms | 145.3 ms |
  | `bench/generic_dispatch.rs` | 375.3 ms | 411.4 ms | 429.2 ms |

  The two libraries are within the noise of each other. Earlier, at load 6, `mpmc_queue`'s verdict
  build ran in 553.5 ms against 544.8 ms for the same compiler's unproved O3 build. Rattle O3
  trails rustc on `generic_dispatch` with or without a verdict
  ([llvm-backend.md](llvm-backend.md)).
- **LLVM:** `rattle-verdict.sh --llvm` has the verdict write the MIR it verified (`--mir`), and
  `tools/mir-llvm/compile.sh --verified` compiles that file alone, after checking its SHA-256; a
  function mir-llvm would stub fails the build. Its alias facts come from `.references` that the
  kit's compiler writes for the program and, in the kit, for the library, whose sources a kit
  accepts only if they rebuild the proved interfaces and bodies byte for byte. Each build keeps the
  verified MIR, its axioms and every tool's SHA-256 in `DANGER_FORK_ROOT/verdicts/<SHA-256 of the
  MIR>` on the host. 3 to 6 s of proof and 2 s of compiling; at load 10, 11 interleaved rounds, medians:
  `alias_kernel` 308.8 ms with a verdict, 309.6 ms without, 689.9 ms under `rustc -O`;
  `mpmc_handwritten` 536.0, 533.6 and 572.1 ms. What it trusts beyond a Rattle verdict is in
  [docs/power.md](power.md), "No guarantee lost".
- **Overflow:** a release build wraps as `rustc -O`'s does, in the library too: integer `sum`
  and `product` step through Rust-dialect `+` and `*`, and 128-bit `*` wraps in place.
  `scripts/release-wrap.sh` overflows each at every width under Rattle O3 and LLVM verdict builds
  and checks that the output equals `rustc -O`'s.
- **Not covered:** `rustc` and AArch64 builds, which get no verdict; `--unproved` builds.

### Cargo verdicts (full & boundary) and Rattle (`.rt`) builds

- **Cargo packages (`--verdict` and `--trust-deps`):**
  [scripts/cargo-verdict.sh](../scripts/cargo-verdict.sh) checks every crate in `crates.tsv` in
  topological order against the pinned proof kit (`current` or `current-release`).
  - When every dependency and the root crate prove cleanly, `danger build Cargo.toml --backend llvm --release --verdict`
    produces a **full verdict** and compiles the SHA-256 verified whole-program MIR via `mir-llvm --verified`.
  - When a third-party dependency crate cannot prove (e.g. raw-pointer `unsafe` without `.antt` proofs),
    strict `--verdict` fails with the exact `antt` obligations. Passing `--verdict --trust-deps` records
    unproved dependency crates in an explicit **Trust Ledger** (`trusted boundary: ...`) while still
    requiring the root crate itself to pass its `antt` theorem — a root crate proof failure always fails
    the build.
- **Native Rattle (`.rt`) and standalone Rust (`.rs`) builds:**
  `danger build` and `danger run` accept `.rt` files, Rattle crate directories (`DIR/src/main.rt`,
  automatically packing sibling `.rt` modules plus `proofs/**/*.antt`, `specs/**/*.antt`, and
  `lemmas/**/*.antt`), and standalone `.rs` files. For `.rt` inputs, `--backend` defaults to `rattle`
  (`rattle-o3` with `--release`, `llvm` with `--target aarch64`) and `--verdict` verifies against the
  crate's own `proofs/` and `specs/` directories.
