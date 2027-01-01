# Backends

Run `danger help backends` for setup and `danger build --help` for compiler flags. The standard installation contains the CLI, local checker runtime, examples and compiled demo. A bare `danger build` of a Cargo package uses `llvm`, which needs the [prebuilt toolchain](#install-the-prebuilt-rattle--llvm-toolchain) and, on Linux, clang 19 and lld (`sudo apt install clang-19 lld-19 llvm-19`). `danger run`, `danger test`, virtual workspaces, `-p` and flags that only Cargo knows use the Cargo and rustc you have installed, as does `--backend rustc`. A panic aborts on every backend but rustc's unless the program [asks for unwinding](unwinding.md#ask-for-unwinding).

| `--backend` | Compiler | Targets |
|---|---|---|
| `rustc` | Cargo for packages, rustc for standalone Rust and Rust generated from `.dg` | Cargo targets, or the host platform for standalone files |
| `rattle` | Rattle’s development compiler | x86-64 Linux, or ARM64 macOS / Linux with a `--target`-capable Rattle binary |
| `rattle-o3` | Rattle with `-O3` | x86-64 Linux, or ARM64 macOS / Linux with a `--target`-capable Rattle binary |
| `llvm` | Rattle MIR, `mir-llvm`, Clang and lld | x86-64 Linux, or `--target aarch64` or `riscv64` Linux ([new-target.md](new-target.md)) |

`danger build FILE.dg --functions`, a `.dg` file's functions as a freestanding C object, always compiles with rustc as a `no_std` crate, for `--target x86_64` or `aarch64` Linux from any host with that rustc target: see [Functions that C calls](cli.md#functions-that-c-calls).

## Native AArch64 Linux

On Linux AArch64, build the native compiler once with
`rattle/rattle/dev/aarch64-native.sh [--library DIR] COMPILER`. `COMPILER` is a
trusted compiler able to emit aarch64-linux, such as an x86-64 prebuilt
toolchain's `bin/rattle` run under a `qemu-x86_64` wrapper. When it is older
than the checkout's library, pass that toolchain's `rattle/library` as
`--library`: the script first builds the checkout's compiler over it, then the
checkout with that native compiler.

```sh
danger toolchain install --version 0.1.24 --target x86_64-unknown-linux-gnu --prefix ~/seed
printf '#!/bin/sh\nexec qemu-x86_64-static ~/seed/bin/rattle "$@"\n' > ~/seed/rattle-qemu
chmod +x ~/seed/rattle-qemu
rattle/rattle/dev/aarch64-native.sh --library ~/seed/rattle/library ~/seed/rattle-qemu
```

The script writes `build/aarch64/rattle` with `libantt_facade.so` beside it
(the compiler binds AnTT through `DT_RUNPATH $ORIGIN`). `danger fast` and
`danger build` then find it with no environment variables, and both default
to the host's AArch64 target. `danger build` with the `llvm` backend also
needs clang-19 and lld-19 (`apt install clang-19 lld-19`).

### What a fresh host needs to prove (none of it z3)

`danger prove` and `--prove` run Danger's built-in pure-`.dg` SMT solver
(`z3_dg`) in the `danger` process itself: live RUP, Farkas and EUF with model
self-checking, no external Z3 binary, no download and no pinned tarball. The
package-z3 release lane that used to stage a pinned z3 for
`aarch64-unknown-linux-gnu` is gone; a fresh AArch64 host that 404s on z3 is
the sign of a `danger` older than that change. Check the solver the binary
carries with `danger doctor` (the Prover row says z3_dg when it is the
built-in one) and prove a small model to see it answer on this host alone:

```sh
danger prove examples/even.dg --brief
```

### Keeping an AArch64 toolchain current

A `toolchain item` ages the same way the CLI does. The always-fresh flow is:
pull this checkout, rebuild the native compiler over a seed
(`dev/aarch64-native.sh [--library SEED]`, above), then package and install
what the result produces, which
[scripts/package-rattle-toolchain.sh](../scripts/package-rattle-toolchain.sh)
stages and `danger toolchain install` accepts:

```sh
danger toolchain install --target aarch64-unknown-linux-gnu --archive DANGER_RATTLE_TOOLCHAIN.tar.gz
danger toolchain status --target aarch64-unknown-linux-gnu
```

`--version VER` takes the archive from GitHub Releases instead of a local
file. `danger toolchain status` names the installed version; the toolchain's
`manifest.txt` carries the `git_rev` it was built from, so "current" is a
diff of that hash against this checkout. `scripts/release.sh` runs the same
route for the published archives, and `scripts/aarch64-smoke.sh` is the
smoke test it gates the archive with
([aarch64-host.md](aarch64-host.md#checks)).

### When a `--verdict` on AArch64 is a decision behind

An AArch64 archive carries the fork's compiler, and its checking MIR is
pinned byte for byte against the x86-64 kit compiler's by
[scripts/aarch64-verdicts.sh](../scripts/aarch64-verdicts.sh): same sources,
two compilers, and the lowered models must agree before the fixture even
explores. With that transport (and FormalInduction.antt's chain mod, named
in [BUILD-INFO](publishing.md) of the archive), a model check — `danger
check --explorer mir`, PASS/FAIL/INCOMPLETE alike — is expected to hold
across the architectures, and the recorded standing run says every channel
agreed for all five entries. What is **not** carried across is a compiled
*proof kit*: Bazel's library proofs, and with them `--backend rattle
--verdict`'s library theorems, still run against the x86-64 kit compiler, so
an AArch64 `--verdict` build needs a reachable x86-64 kit and stays a
decision ([publishing.md](publishing.md), "Verdicts on the AArch64
artifacts"), not a download. The fixture is what accepts the next step of
that decision — it needs the two compilers, both standard-library interface
sets (the x86-64 kit's, and the archive's own `stdlib-built`) and one of
`peterson.dg`'s feature variants to end inside the preemption bound; it
exits nonzero, never a silent pass, when they mismatch.

For a standalone `.dg`, the CLI generates one native Rust file with its runtime embedded. Both local rustc and Rattle compile that file. A mixed Cargo package with `.dg` modules uses the fork's own lowering with a Rattle backend. A `.rt` file or project chooses `rattle` by default, `rattle-o3` for `--release` or `llvm` for `--target aarch64` or `riscv64`. Choose `--explorer` separately when checking a model.

### ARM64 data prefetch

The macOS ARM64 Rattle compiler bundled with toolchain 0.1.24 can trap
on a prefetch in a large input even when a small input works. Use the
default Cargo build on that release. When packaging on Apple silicon,
`scripts/package-rattle-toolchain.sh` builds and runs a release program
with the staged compiler and library to test prefetch and file cloning.

The ARM64 Rattle backend accepts a single `prfm` data hint such as
`asm!("prfm pldl1keep, [{p}]", p = in(reg) ptr, options(nostack))`.
It evaluates the address once and issues the requested load or store hint
for L1, L2 or L3. The template must use one register with no displacement
or outputs. Use the LLVM backend for general inline assembly.

[ArmPrefetch.antt](../proofs/src/ArmPrefetch.antt) proves that the instruction
word preserves the address and opcode fields and encodes all three hint
choices. This says nothing about whether a processor will act on the hint.

### File handles on Apple silicon

Rattle's `File::try_clone` requests a new descriptor numbered at least three
with close-on-exec set. The ARM64 runtime calls Darwin's `F_DUPFD_CLOEXEC`
in one operation. The SDK header defines the command and the platform C
compiler places its third argument at the stack pointer. The descriptor
test checks flags, minimum values, errors and the lifetime of a clone.
[DarwinFd.antt](../proofs/src/DarwinFd.antt) proves the argument width and
stack bounds in `variadic_slot` and the success bound in `descriptor_result`.

## Install the prebuilt Rattle + LLVM toolchain

On Apple Silicon macOS (`aarch64-apple-darwin`), Linux x86-64 (`x86_64-unknown-linux-gnu`) and
Linux aarch64 (`aarch64-unknown-linux-gnu`, from release 0.1.27 on), you do not need to bootstrap
Rattle from source:

```sh
danger toolchain install
danger doctor --backend rattle-o3 --probe
danger doctor --backend llvm     # also looks for clang and lld on this machine
```

This downloads and SHA-256-verifies the prebuilt `danger-rattle` + `mir-llvm` archive from GitHub Releases into `~/.danger/toolchain/<target>/`, where Danger discovers it automatically (no environment variables required). Check the active toolchain with `danger toolchain status` or print its path with `danger toolchain path`.

## Use a Rattle checkout on Linux

If `rattle` on your `PATH` points into a built checkout, Danger can find its library automatically. With a working [upstream Rattle](https://github.com/anthropics/rattle) build, point `RATTLE_SOURCES` at the directory containing `build/rattle` and `library/`. Danger also accepts the repository root containing `rattle/`. Set `RATTLE` explicitly if you built a different executable.

```sh
export RATTLE_SOURCES="$HOME/rattle/rattle"
export RATTLE="$RATTLE_SOURCES/build/rattle"
danger doctor --backend rattle --probe
danger run "$RATTLE_SOURCES/tests/first_programs/bank"
```

Upstream revision `3237c1496` was tested with `.rt` and `.rs` files, Cargo binaries, and the MIR explorer. On that revision, running `danger run --on-host` from each of the 26 directories in [Rattle’s first programs](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/first_programs) produced byte-for-byte matches for every `expected.txt`. Twenty finished normally and six hit their expected panics. This checks native execution, including a linked entry point. It does not establish a safety verdict.

A direct development build needs no Bazel outputs or LLVM tools. The first MIR check can take longer while Danger prepares the standard library.

When using a source checkout, Danger compiles the library from that same checkout. An old `bazel-bin` directory can stay in place. MIR checks cache the library by the compiler binary, library source names and contents, build mode and panic strategy. To supply compatible prebuilt interfaces explicitly, set `RATTLE_LIBRARY` on the Linux host. Unset it to return to source discovery.

For a prebuilt toolchain, set `DANGER_TOOLCHAIN` to the directory containing `bin/rattle`. For LLVM, set `MIR_LLVM` to a built `tools/mir-llvm` directory and make Clang 19 and lld available on the Linux host. To check `.dg` models through MIR or compile mixed crates, use the [Danger fork](rattle-fork.md). The probe lists supported features and detects an installed release proof kit.

## Build local Rattle dependencies

Use `--rattle-deps` to include the libraries a Rattle project declares in `BUILD.bazel`. From a Rattle checkout, try the chunks example.

```sh
cd examples/chunks/tests
danger build --rattle-deps
danger run --rattle-deps --on-host
```

Use `danger check --rattle-deps` to explore a program or type-check a library. Add `--verbose` to see which crates Danger prepares. Ordinary commands without the flag continue to stage one crate.

Danger reads literal `rattle_library`, `rattle_binary` and `program_test` declarations within one `MODULE.bazel` workspace. It follows local labels such as `//examples/chunks` and `//path/to:crate`. It sends referenced source files and literal includes to your configured host. The host supplies the standard library. Danger neither evaluates Starlark nor runs Bazel tests.

A module declared with `mod name;` may link to another `.rt` file. Both paths must be tracked in the same Git checkout and belong to the same Bazel workspace. Danger copies the target’s contents under the declared module name. A linked directory, build file or included resource is refused.

If a rule needs Bazel, Danger shows the unsupported setting before contacting the host. When the project declares a literal target name, the diagnostic suggests a command such as `bazel build //examples/zlib:compress`. Run it on Linux inside a trusted checkout. Danger never runs Bazel for you.

These builds skip proofs. Use the project's Bazel rules for proofs, external repositories, linked entry points, dynamic targets or target-specific compiler settings. For an x86-64 release build, Danger will require explicit `--unproved` before skipping the usual proof.

### Compatibility check

On [upstream revision `3237c1496`](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples), the stock compiler accepted 20 libraries and five programs through `--rattle-deps`. The other 19 targets needed Bazel settings or aliases. The chunks, rounding and both ray-tracer test programs ran successfully. The expression compiler CLI was compile-tested. This exercise covers unproved builds.

## Build from another machine

Choose a trusted Linux host. `DANGER_BUILD_HOST` is a shell command that accepts a Bash script on standard input. It takes precedence over local toolchain settings. Set paths **on the remote machine**. For a checkout at `~/rattle` on a host named `builder`, use the following in your local shell.

```sh
export DANGER_BUILD_HOST='ssh builder "RATTLE_SOURCES=~/rattle/rattle RATTLE=~/rattle/rattle/build/rattle bash -s"'
danger doctor --backend rattle --probe
danger run hello.rs --backend rattle --on-host -- 'two words'
danger build hello.rs --backend rattle -o hello-linux
```

Use `export DANGER_BUILD_HOST='ssh builder bash -s'` if the remote shell already sets the variables. With the conventional fork layout, the default compiler is `$DANGER_FORK_ROOT/rattle/rattle/build/rattle` and the default LLVM directory is `$DANGER_FORK_ROOT/mir-llvm`. `DANGER_FORK_ROOT` defaults to `~/danger-fork` on the host.

From PowerShell, configure a Linux host with OpenSSH. The Windows CLI passes the host command to `cmd.exe`. Only the Linux machine needs Bash.

```powershell
$env:DANGER_BUILD_HOST = 'ssh builder "RATTLE_SOURCES=~/rattle/rattle RATTLE=~/rattle/rattle/build/rattle bash -s"'
danger doctor --backend rattle --probe
danger run hello.rs --backend rattle --on-host
```

- `danger doctor` inspects local tools and configuration. Only `--probe` contacts the build host. It sends no project source.
- `build` downloads a Linux executable. Keep connection banners off standard output. `run --on-host` executes in the build's temporary directory with standard input closed. It forwards arguments, output and exit status. It does not stage additional runtime data files.
- For a custom local launch, set `DANGER_RUNNER` to an executable that accepts the Linux binary path followed by its arguments. For a foreign Linux architecture the built-in runner uses `qemu-aarch64` or `qemu-x86_64`.
- Remote builds send code to the selected host. Standalone inputs include referenced modules and literal include files. Rattle projects can include `.antt` proofs. For a linked `src/main.rt` or `src/lib.rt`, both the link and the target `.rt` file must be tracked in the same Git checkout. Danger copies the entry file contents and looks for modules in the original project. Other symlinks are skipped during standalone source discovery. Alternate Cargo builds run build scripts and macro expanders locally, then send prepared sources, dependencies and build-script outputs. Only build projects and use hosts you trust.
- When cross-compiling, Danger asks Cargo to run build scripts with the destination’s `TARGET` and `CARGO_CFG_*` settings. This lets gzippy select its x86 assembly only for x86-64 Linux. If Cargo needs the target standard library, install it on the machine running Danger with `rustup target add x86_64-unknown-linux-gnu` or `rustup target add aarch64-unknown-linux-gnu`. A standalone package without build scripts or dependencies skips this step.
- Rattle supports a subset of Rust. If a crate requires an unsupported compiler feature or native dependency, `danger build --cargo` uses your usual Cargo build for Rust sources.

## Use local dependencies for Rattle and LLVM

Cargo dependencies sometimes need native libraries that these backends
cannot link. To supply a local implementation for an application, put
the following tables in that package's `Cargo.toml`.

```toml
[package.metadata.danger.rattle]
cfg-features = ["portable"]

[package.metadata.danger.rattle.dependencies]
codec_sys = "ports/codec_sys/lib.rs"
native_tracing = false
```

`danger build --backend llvm` and `--backend rattle-o3` now use the local
`codec_sys`. They omit the direct dependency `native_tracing`. Any live
reference to an omitted dependency still produces a compiler error.
The CLI prints a summary of the port when it applies it.

- Use the name the source imports, including renames and underscores.
  Mappings apply only to active direct dependencies of the selected
  package. Other consumers keep the original dependency.
- Supply a regular `.rs`, `.rt` or `.dg` file inside the package. The
  replacement gets the package edition, core and std. Keep its sibling
  modules in the same directory. It has no dependencies of its own.
- `cfg-features` adds `cfg(feature = "portable")` to this package's Rattle
  compilation. Cargo resolves the original graph and runs its build scripts
  as usual. Use `--features` for actual Cargo features and optional dependencies.
- The normal Cargo build is unchanged. Rattle checks and verdicts using
  this port cover the selected implementations. Test replacements against
  the original libraries, especially for unsupported operations.

[gzippy](gzippy-port.md#run-the-current-port) uses this to build on Linux.

### Repeat LLVM builds

On Linux, `danger build --backend llvm` can reuse the last unproved Cargo
executable for each program, build mode and architecture. Danger still
prepares the crates, emits LLVM IR and builds the runtime objects. It skips
optimization and linking only if the inputs, compiler and linker match
and the cached executable passes a SHA-256 check. A failed check or an
unrecognized toolchain falls back to a full build. Verdict builds always
follow the verification path.

Set `DANGER_LLVM_CACHE=verbose` on the build host to see reuse, or
`DANGER_LLVM_CACHE=off` to force a rebuild. To reclaim space, remove
the `llvm` subdirectory under `DANGER_BUILD_DIR`. The usual Linux location
is `~/.cache/danger/build/llvm`.

## Proof selection

For standalone x86-64 Linux programs, `--release` on a Rattle or LLVM backend requests a memory-safety verdict. Cargo builds, ARM64 builds and development builds require an explicit `--verdict`. A missing proof kit stops the build. Use `--unproved` only to opt out deliberately. A build without a verdict says `(unproved)`. The rustc backend uses the standard Rust toolchain and issues no verdict.

A safety verdict and a model check answer different questions. The verdict concerns the compiled program under the proof kit’s assumptions. For `.dg`, that program is the generated native code. To check an invariant or find a failing schedule, run `danger check` on the model. The local explorer searches sequentially consistent schedules and checks for races involving weaker atomic orderings. A refusal or incomplete search gives no pass. Neither command certifies all weak-memory behaviors of an arbitrary program. See [what Danger checks](power.md).

## Comparing native builds from a checkout

```sh
./danger build examples/paxos.dg --backend rustc
./danger run examples/paxos.dg --backend rattle-o3 --on-host
scripts/backends.sh --rounds 11 --variant crossbeam_fix examples/mpmc_queue.dg
```

`scripts/backends.sh` runs every build on the build host, AArch64 under `qemu-aarch64`, and
compares each one's exit status and sorted standard output with the rustc build's. All six
examples agree on all five builds. Two examples print what depends on the schedule, so the
script compares less there:
- **Paxos:** which value is chosen, and at which ballot. Each run's proposers must agree.
- **Epoch reclamation:** the newest version a reader saw before it finished.

**Timing.** `mpmc_queue.dg` with `crossbeam_fix`: 2 producers and 1 consumer move 4M items, 11
interleaved rounds, wall time from the program's own clock, on the build host (16 vCPUs, load
average about 6 from other work):

| Backend | Median (ms) | Min | Max | vs rustc |
|---|---|---|---|---|
| `rustc -O` | 545.1 | 489.5 | 591.5 | |
| Rattle dev | 568.3 | 531.8 | 610.0 | +4.3% |
| Rattle O3 | 559.9 | 490.4 | 597.0 | +2.7% |
| LLVM, x86-64 (`-march=x86-64-v3`) | 597.6 | 532.5 | 636.7 | +9.6% |
| LLVM, AArch64 under qemu | 584.2 | 426.1 | 624.8 | emulated; not a speed |

All four native builds are within 10% of rustc. As in
[docs/llvm-backend.md](llvm-backend.md#benchmarks), the queue is bound by
contention, not code generation, so this does not rank the backends. Rattle runs `relaxed` as
acquire and release, and so does the LLVM backend, which reads Rattle's MIR.

### Verdicts

A standalone x86-64 release build with `rattle`, `rattle-o3` or `llvm` requests a **verdict**
by default. Rattle must prove the emitted file, runtime included, safe against its proved standard library.
With Rattle's backends the executable is the one the verdict compiles; with `llvm` it is compiled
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
- **Limits**. The rustc path has no Rattle verdict. AArch64 builds and Cargo packages
  do not request one by default. Use `--verdict` with a compatible toolchain to require one.

### Cargo proof scope

With `--backend rattle`, `rattle-o3` or `llvm`, add `--verdict` to require [crate proofs](../scripts/cargo-verdict.sh) in dependency order. The output lists the proved crates and any trusted dependencies. A failed root proof always stops the build.

| Result | What ran |
|---|---|
| `whole-program safety verdict` | Every crate proved and the linker checked the program. LLVM compiles the verified MIR and checks its SHA-256. |
| `crate proofs only` | `--lib` stopped at the crate proofs. There is no executable to verify. |
| `root crate proved with trusted dependencies` | `--trust-deps` allowed at least one dependency to go unproved. The executable is linked without a whole-program verdict. |

Whenever there is no final link verdict, Danger runs Rattle’s `typing` step on each proved crate to check MIR types and static initialization. Linking a program with trusted dependencies uses the library sources bundled in the matching kit.

Omit `--trust-deps` to require proofs of every dependency. If you specify it and every dependency proves, the binary still gets a whole-program verdict. The flag cannot bypass a failure of that final verdict. With `--lib --trust-deps` the same dependency exception applies to crate proofs.

### Standalone programs

`danger build` and `danger run` accept `.rt` files, Rattle crate directories (`DIR/src/main.rt`,
  automatically packing sibling `.rt` modules plus `proofs/**/*.antt`, `specs/**/*.antt`, and
  `lemmas/**/*.antt`), and standalone `.rs` files. For `.rt` inputs, `--backend` defaults to `rattle`
  (`rattle-o3` with `--release`, `llvm` with `--target aarch64`) and `--verdict` verifies against the
  crate's own `proofs/` and `specs/` directories.
