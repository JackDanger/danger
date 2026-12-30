# Danger

**Agents: start with [AGENTS.md](AGENTS.md)**, or run `danger help agents`.

**Danger is Rust with its concurrency checked.** Keep your Cargo or Go project, write the parts that share state as `.dg` models, and `danger check` explores their schedules and shows you the exact one that breaks a rule. `danger build` compiles the same source.

- **Checked:** invariants, deadlocks, progress and refinement, over every schedule of a finite model. `danger check --prove` goes further for simple atomic invariants and proves them for any number of steps.
- **Fast to iterate:** `danger fast` rebuilds a small program in about 20 ms after an edit, and a
  package of 90,000 lines in under 100 ms.
- **Fast to run:** what the model shows is unobservable, the compiler can remove. [Measurements](#native-performance) below.
- **Proved memory-safe on request:** `danger build --verdict` proves the compiled program safe or fails. Builds without it say `(unproved)`.

You can change one `.rs` file to `.dg` at a time.

I built this to help me push [my concurrent gzip implementation](https://github.com/JackDanger/gzippy) further than Rust could take it.

Ask your agent `"rewrite the concurrent parts of this in github.com/JackDanger/danger"` and `danger check` will show you the exact state combinations and whether your code violates its invariants.

In a Cargo package, `danger build` and `danger build --release` compile with the optimized Danger-native LLVM [backend](docs/backends.md) by default. It reads a large subset of Rust. If a crate hits a current compiler limit, Danger prints the exact `danger build --backend rustc` command to fall back to `rustc`. An optimized LLVM build takes longer than Cargo's, so use `danger fast` while you edit.

Dependencies come from crates.io as usual. Some published crates use Rust that Danger does not read yet, so it compiles a [patched copy](docs/rust-reach.md#source-patches) of those. The build names each patched package and its version, and says when a version is one the patches were not checked against. Your own code is never patched, and `--backend rustc` compiles every crate as published.

A panic ends the program unless you ask for unwinding. If your code relies on `catch_unwind`, or on a thread's `join` returning `Err`, Danger warns you and names the setting. Plain Cargo accepts it too:

```toml
[package.metadata.danger]
panic = "unwind"
```

For fast incremental development cycles, use `danger fast`:

```sh
danger fast              # fast incremental dev build (Rattle backend)
danger fast --watch      # rebuild automatically on save
danger build --release   # aggressively optimized Danger-native LLVM build
```

Note: huge thanks to [xymoxy](https://github.com/xymoxy/rattle) for building the native ARM64 and macOS Rattle backend we're using, [bthnmrgz](https://github.com/bthnmrgz) for its ARM64 optimization passes, and [roscopeco](https://github.com/roscopeco/rattle/tree/arm64-verified) for pushing verified ARM64 Rattle forward.

## Getting started
`brew install jackdanger/tap/danger` or:

```sh
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash
```

That is all you need to check models and to build with `rustc`. To compile Cargo packages with Danger's own back ends, add the prebuilt toolchain. On Linux the LLVM back end also needs clang 19 and lld:

```sh
danger toolchain install
sudo apt install clang-19 lld-19 llvm-19   # Debian 12, Ubuntu 24.04 or later
danger doctor --backend llvm               # says what is missing
```

Older Debian and Ubuntu releases get clang 19 from [apt.llvm.org](https://apt.llvm.org).

## Native performance

Danger's build is **1.4×–4× faster than `rustc`** on the five programs that still do their work at run time, and **20×–58× faster** on the three where the compiler removes it. The last column says which is which.

Median **milliseconds per run** on an Intel Core i9-14900K and an AMD EPYC 7282. Lower is faster. The Rust builds used rustc 1.100.1.

| Workload | Intel Danger | Rattle | rustc | AMD Danger | Rattle | rustc | What the measured build did |
|---|---:|---:|---:|---:|---:|---:|---|
| [Shared counter](bench/agent/counter/counter.dg) | _0.79_ | 57.20 | 45.77 | _1.16_ | 42.89 | 42.12 | **Removes the work:** each worker adds once |
| [Peterson’s lock](examples/peterson.dg) | _34.04_ | 39.38 | 50.98 | _19.69_ | 27.81 | 34.73 | Same work, better polling |
| [Single-slot handoff](bench/agent/handoff/handoff.dg) | _28.11_ | 28.78 | 39.21 | _23.18_ | 23.24 | 36.94 | Same transfers, one atomic word instead of two |
| [Fixed-input checksum](bench/agent/checksum/checksum.dg) | _0.78_ | 34.81 | 35.21 | _1.14_ | 26.50 | 27.63 | **Removes the work:** computed at compile time |
| [Self-delivery](bench/native/inbox.dg) | _4.59_ | 9.92 | 12.31 | _7.91_ | 11.21 | 14.60 | **Removes** the queue and the allocations |
| [Two-thread stream](bench/native/stream.dg) | _1.71_ | 5.00 | 5.08 | _2.67_ | 4.99 | 10.76 | Same digest, sends batched |
| [Single-owner mutex](bench/native/ordinary_lock.dg) | _0.73_ | 24.83 | 25.07 | _1.12_ | 22.79 | 24.31 | **Removes the work:** locks once, not per iteration |
| [Eight workers, runtime inputs](bench/agent/blocks/blocks.dg) | — | — | — | _24.20_ | 83.18 | 85.08 | Same work, eight keys at a time |

The first seven workloads ran on two cores sharing an L3 cache. The last used eight physical cores across four L3 caches. [See the inputs and timings](bench/README.md#december-21-2026).

Danger can [combine unobserved increments](PROTOTYPE.md#unobserved-increments), [compute a fixed checksum at compile time](PROTOTYPE.md#closed-scalar-folds), and [store a readiness flag and a bounded payload in one atomic word](PROTOTYPE.md#a-single-reusable-slot). In the eight-worker case, workers claim blocks at runtime. The rewrites that remove work match specific shapes: a counter that adds 2, or a second counter beside the first, keeps its loop today. Since these runs the compiler has learned to publish the handoff once and to send only the stream's first message, so a new measurement of those two would also count removed work. These are unproved builds, and the results cover the measured programs and machines.

### What changed in a real application

In [gzippy](docs/gzippy-port.md#run-the-current-port), a compressor worker can check whether its own ring slot is free. Previously all workers watched one shared counter. The [proof](https://github.com/JackDanger/gzippy/blob/danger/proofs/src/Ring.antt) shows that both checks grant the same reuse permissions.

| [25 rounds on eight AMD cores](bench/gzippy-2026-12-22/README.md), median ms | gzippy main (rustc) | Port (Cargo) | Port (Rattle O3) | Port (Danger LLVM) | LLVM time vs Cargo on the port |
|---|---:|---:|---:|---:|---:|
| Compression, level 1 | 419.77 | 393.60 | 395.61 | **385.63** | −2.0% |
| Compression, level 6 | 1,027.17 | **876.05** | 1,152.56 | 897.30 | +2.4% |
| Decompression | 274.14 | 256.22 | 202.11 | **181.76** | −29.1% |

All three port columns use [gzippy’s `danger` branch](https://github.com/JackDanger/gzippy/tree/6117fc04). Its Cargo targets start in `src/main.dg` and `src/lib.dg`. Plain `cargo build --release` compiles them with rustc and gets the scheduler change too. At level 6 the port took 14.7% less time than gzippy’s `main` with the same compiler.

On Linux, `danger build --release --backend llvm` and `--backend rattle-o3` select the port’s feature flags and local dependencies. These builds ran without a whole-program proof. LLVM cut decode time by 29.1% on the reference gzip and took 1.5% longer on a [second encoding of the same input](bench/gzippy-2026-12-22/README.md#other-gzip-streams). The [previous comparison](bench/gzippy-2026-12-21/README.md) isolates the scheduler change.

Two compiler changes also sped up gzippy without changing its source.

- On the portable build, Danger LLVM used the [known length of array iterators](docs/llvm-backend.md#fixed-size-array-loops) to unroll a hot loop. Level 1 fell from 449 to 399 ms, winning 19 of 20 runs against the previous compiler.
- On x86-64, [narrow additions](docs/llvm-backend.md#narrow-integer-offsets) cut decode from 399 to 189 ms on one stream. A second encoding of the same file took 171 ms either way.

Reusing [empty heap segments](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#why-the-parquet-gap-shrank) cut the time to decode a compressed Parquet file from 686 to 599 ms. Rustc took 594 ms. The allocator reused more memory between bursts, increasing median peak memory in that test from 192 to 215 MiB.

## See a lost update

Run `danger demo` to see two workers lose an increment. The [source](bench/agent/counter/counter.dg) uses Danger’s `invariant` declaration to name a rule. The author chose the name `nothing_lost`.

```
  invariant nothing_lost:
      !(worker[0].done() && worker[1].done())
      || count == 2 * ROUNDS;
```

Once both workers finish, the counter must equal twice the number of rounds. The `&&` checks whether both workers finished. The race happens when they both read the same count before either stores its increment.

The demo runs two model checkers compiled from this file. Try `danger demo --trace` to see the exact schedule that breaks the rule. It works offline without Rust.

## Use your Rust code

Run `danger` in a checkout to see what it found. Then run `danger check`.

- **Rust package** — Danger runs Cargo and tells you what was type-checked. Try `danger demo` to see a model without adding files to the package.
- **Package with concurrency models** — Danger discovers the models under `src/` and checks each default case. A standard install runs self-contained models locally. Use `danger test` for all expected results, including deliberately broken variants, or `danger check --cargo` for Rust alone.

The local and MIR explorers have no default state-count limit. For a quick
first pass, try `danger check --max-states 200000`. If another distinct state
would exceed the limit, `INCOMPLETE` means there is no verdict. Omit the flag
to start a fresh search without that limit.

The [local explorer](docs/explorer.md#local-state-storage) can move older
records to disk. It checked two progress properties on a
[50,000,003-state repeating counter](bench/STATE_SPACE.md#large-loops)
in about 23 seconds on one AMD core. The [MIR explorer](docs/gzippy-port.md#checking-inside-the-package)
checked 242,287 states inside gzippy’s reorder window. It keeps state keys
in memory. Both explorers need a finite model and enough time and storage.

For a Cargo workspace you can use the commands you already know.

```sh
danger fast              # fast incremental dev build
danger build --release   # optimized Danger-native LLVM build
danger build --backend rustc --release   # explicit rustc fallback
danger check --workspace --all-targets --json
danger test --workspace
danger run --bin server -- --help
```

For a fresh Cargo app, run `danger new my-app`. You can use `danger +stable build`, `danger fmt --check` and `danger clippy`. `danger cargo build --help` shows every flag supported by your Cargo version.

A single file works too. Try `danger run hello.rs`, `danger check lib.rs --json`, or `danger test hello.rs`. For both a Cargo workspace and a single file, an agent can read `outcome: "type_checked"` or the compiler diagnostics from one JSON result. Checking schedules requires a model or the optional MIR explorer.

For a larger example, [build gzippy and check its scheduler](docs/gzippy-port.md#run-the-current-port). `danger check` finds five models. `danger test` compares 39 results with their expectations. Run `danger check --variant skip_recheck` to see how a missed wakeup can deadlock the decoder.

## Give your agent a reproducible task

> Model the part of the queue that hands a slot from producer to consumer. Keep the model small. Add an invariant that a slot can’t be consumed twice and an intentionally broken variant that violates it. Show me the failing schedule, the fix, and what the model leaves out.

```sh
danger test counter.dg --list --json
danger test counter.dg --json
danger check counter.dg --variant racy --json
```

The first command lists cases without running them. Each case includes a `replay` argument array. The second compares results with the file’s `expect` lines. The third returns a counterexample. `danger audit counter.dg` then shows which bugs the claims would miss. A pass covers the model and bounds you ran. An incomplete search leaves the question open. See the [CLI guide](docs/cli.md) for exit codes, JSON fields, and CI examples.

## Already using Rattle?

Install the prebuilt Rattle + LLVM toolchain on Apple Silicon macOS or x86-64 Linux with one command:

```sh
danger toolchain install
danger doctor --backend rattle-o3 --probe
danger new --rattle my-worker
cd my-worker
danger run
danger check
```

Danger also finds a built [Rattle](https://github.com/anthropics/rattle) checkout automatically on `PATH` or inside this repository's [`rattle/`](rattle/) directory, or via `RATTLE_SOURCES` / `RATTLE`.

Danger discovers Rattle projects with `src/main.rt` or `src/lib.rt`. Try `danger new --rattle --lib math` to start a library. In a project with both files, `danger check` explores the program and `danger check --lib` type-checks the library.

If your program imports another local Rattle crate, try `danger build --rattle-deps`. It reads [literal dependencies in `BUILD.bazel`](docs/backends.md#build-local-rattle-dependencies) without running Bazel. Use Bazel for multi-crate proofs.

For supported Rust code, try `danger build --backend rattle` or `danger check --explorer mir --bin server`. From a Mac, you can build and run on a [configured Linux host](docs/backends.md) with `danger run --on-host`.

The standard installer includes the local checker. Rattle supports a subset of Rust and needs its own toolchain. The [Danger fork of Rattle](rattle/) ([design & build notes](docs/rattle-fork.md)) lives directly in this repository and adds in-crate checking, weak-memory proofs, and native builds of [mixed Rust and Danger packages](examples/mixed_cargo). With a configured Rattle toolchain, Danger checks Cargo models in their parent crate. You can still choose `--explorer local` for self-contained modules.

## Contributing & Credits

Danger is a single-repo workspace: the Rust CLI and local checker live in [`crates/`](crates/) and the Danger fork of Rattle, AnTT, and `mir-llvm` lives in [`rattle/`](rattle/). See [CONTRIBUTING.md](CONTRIBUTING.md) to get a checkout building and tested in seconds.

- **Rattle, AnTT, and the formal x86 model:** built on Anthropic's [`anthropics/rattle`](https://github.com/anthropics/rattle) (Apache 2.0; see [`rattle/NOTICE`](rattle/NOTICE) and [`rattle/CHANGES.md`](rattle/CHANGES.md)).
- **ARM64 / Apple Silicon Rattle backend:** grateful to [xymoxy](https://github.com/xymoxy/rattle) for building the native ARM64 & macOS Rattle port and direct Mach-O / AArch64 backend we use, [bthnmrgz](https://github.com/bthnmrgz) for its ARM64 optimization passes, [roscopeco](https://github.com/roscopeco/rattle/tree/arm64-verified) for the verified ARM64 Rattle work, and [Morten Punnerud-Engelstad (`punnerud/rattle-mpe`)](https://github.com/punnerud/rattle-mpe) (Apache 2.0) for native Apple Silicon Rattle MPE, ARM64 ordering and post-link bridge proofs (`ArmSpawnOrder.antt`, `ArmDependencies.antt`, `ArmHandovers.antt`, `ArmPostLink.antt`), full `M7-validate` instruction-level Mach-O/ELF & deterministic relink validation (`danger validate-arm64`), and transparent proof-status tracking.
- **Evidence auditing, proof lockfiles, bisect & CI reporting:** grateful to [`apenugon/maraca`](https://github.com/apenugon/maraca) (Apache 2.0) for the static AnTT axiom/proof-hole audit, vacuous-claim detection, top-level and `spec`-scoped lemma ablation, workspace proof lockfile (`danger lock` / `danger.lock.json`), proof-failure git bisect (`danger bisect`), and verification-evidence/receipt patterns we adapted; to [`mysticriverx/maracas`](https://github.com/mysticriverx/maracas) (Apache 2.0) for the `--protect-specs` specification-drift CI guard (extended with Z3 semantic strengthening); to [`guizo-lang/guizo`](https://github.com/guizo-lang/guizo) (Apache 2.0) and [`rattlex-org/rattlex`](https://github.com/rattlex-org/rattlex) (Apache 2.0) for AnTT elaborator/lexer/deserialization soundness fixes (`E269`/`E280`/`E288`/`E307`, P0-04 wire checks, and Unicode operator/identifier homoglyph blocking, alongside Danger's `--dual-kernel` `antt-core` independent recheck); and to [`Krshs90/rattle-guard`](https://github.com/Krshs90/rattle-guard) (MIT) for pioneering adversarial "cheat" contract synthesis (`cheat_accepted`, `--suggest`, and `--refuse` in `danger audit`), Unicode confusable detection, SARIF 2.1.0 CI reporting, and verifiable proof-receipt patterns in the Rattle ecosystem.
- **Community Rattle ecosystem & target models:** grateful to [`openrattleorg/rattle`](https://github.com/openrattleorg/rattle) (Apache 2.0) and [`rattle-foundation/rattle`](https://github.com/rattle-foundation/rattle) (Apache 2.0) for continuing Rattle as an open community project and inspiring Danger's formal GPU PTX (`PtxScopes.antt`), Vulkan/SPIR-V (`SpirvMemory.antt`), and Windows x86-64 ABI/TSO (`Win64Model.antt`) AnTT proof modules.


## Where to go next

- [Prove contracts across Cargo members](docs/formal-induction.md#rust-contracts-in-a-cargo-workspace)
  or [replay a Boolean dependency proof](docs/cli.md#replay-a-rust-dependency-contract-without-an-smt-solver).
- [Check linearization at completion](docs/cli.md#linearization-at-completion) against a sequential spec.
- [Simulate a failure and replay its trace](docs/cli.md#deterministic-simulation) with
  [crash recovery](docs/formal-analysis.md#storage-specifications) or
  [partial synchrony and Byzantine voters](docs/cli.md#partial-synchrony-and-byzantine-voters).

- [Installation](docs/installation.md) covers Homebrew, Windows, shell completion, and building from a checkout.
- [Tutorial](docs/tutorial.md) walks through message loss, starvation, refinement, and memory ordering.
- [Auditing claims](docs/audit.md) finds the bugs that a model's claims would let through.
- [Backends](docs/backends.md) explains Linux targets, remote builds, and optional memory-safety proofs.
- [Language guide](docs/syntax-v3.md) describes what you can model. [Proofs](proofs/README.md) and [limitations](docs/power.md) explain what the results mean.
- [Rust compatibility](corpus/report.md) tracks how much Rust the optional compiler accepts.

## License

Danger is licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for full copyright and attribution details for included upstream and third-party components (`anthropics/rattle`, `xymoxy/rattle`, `openrattleorg/rattle`, `apenugon/maraca`, `punnerud/rattle-mpe`, `musl`, LLVM `compiler-rt`, and LLVM `libunwind`). Danger is not affiliated with, sponsored by, or endorsed by Anthropic PBC or Open Rattle.
