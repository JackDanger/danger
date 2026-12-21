# Danger

**`danger build` is a drop-in replacement for `cargo build` in an ordinary Rust workspace** that _also_ gives you the benefits of [Rattle](https://github.com/anthropics/rattle). It uses your installed Cargo and rustc, with your manifests, build scripts, flags, and target directory. You can incrementally change `.rs` files to `danger`'s `.dg` files to add compile time formal proofs for concurrency and state modeling.


I use this to assert thread and process schedules that even the most exhaustive integration tests are poor at.

Ask your agent "rewrite the queuing parts of this in danger" and it'll show you the exact state combinations and whether your code violates its invariants.

It runs anywhere Rust runs. You can use Rattle's superfast backend for your dev cycle on both x86-64 and ARM64 / Apple Silicon — huge thanks to [xymoxy](https://github.com/xymoxy/rattle) for building the native ARM64 and macOS Rattle backend we're using, [bthnmrgz](https://github.com/bthnmrgz) for its ARM64 optimization passes, and [roscopeco](https://github.com/roscopeco/rattle/tree/arm64-verified) for pushing verified ARM64 Rattle forward:

```
danger build --backend rattle
```

## Getting started

```sh
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash
```

## Native performance

On these concurrency workloads, Danger runs **1.4×–4× faster than `rustc`** on contended runtime coordination, and **20×–58× faster** where its model lets the compiler eliminate contention or fold work at compile time.

Median **milliseconds per run** on my AMD EPYC 7282. Lower is faster. Rustc is the latest v 1.100.1

| Workload | Intel Danger | Rattle | rustc | AMD Danger | Rattle | rustc |
|---|---:|---:|---:|---:|---:|---:|
| [Shared counter](bench/agent/counter/counter.dg) | _0.79_ | 57.20 | 45.77 | _1.16_ | 42.89 | 42.12 |
| [Peterson’s lock](examples/peterson.dg) | _34.04_ | 39.38 | 50.98 | _19.69_ | 27.81 | 34.73 |
| [Single-slot handoff](bench/agent/handoff/handoff.dg) | _28.11_ | 28.78 | 39.21 | _23.18_ | 23.24 | 36.94 |
| [Fixed-input checksum](bench/agent/checksum/checksum.dg) | _0.78_ | 34.81 | 35.21 | _1.14_ | 26.50 | 27.63 |
| [Self-delivery](bench/native/inbox.dg) | _4.59_ | 9.92 | 12.31 | _7.91_ | 11.21 | 14.60 |
| [Two-thread stream](bench/native/stream.dg) | _1.71_ | 5.00 | 5.08 | _2.67_ | 4.99 | 10.76 |
| [Single-owner mutex](bench/native/ordinary_lock.dg) | _0.73_ | 24.83 | 25.07 | _1.12_ | 22.79 | 24.31 |
| [Eight workers, runtime inputs](bench/agent/blocks/blocks.dg) | — | — | — | _24.20_ | 83.18 | 85.08 |


The first seven workloads ran on two cores sharing L3 cache. The last used eight physical cores. On cores in **different L3 caches**.

I spent months performance tuning [gzippy](https://github.com/JackDanger/gzippy)'s parallel compression and decompression logic and now `danger check` handles that for me.

The source model matters. Danger can [combine unobserved increments](PROTOTYPE.md#unobserved-increments), [compute a fixed checksum at compile time](PROTOTYPE.md#closed-scalar-folds), and [store a readiness flag and a bounded payload in one atomic word](PROTOTYPE.md#a-single-reusable-slot). In the eight-worker case, workers claim blocks at runtime. These results cover the measured programs and machine.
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

For a Cargo workspace you can use the commands you already know.

```sh
danger build --release
danger check --workspace --all-targets --json
danger test --workspace
danger run --bin server -- --help
```

For a fresh Cargo app, run `danger new my-app`. You can use `danger +stable build`, `danger fmt --check` and `danger clippy`. `danger cargo build --help` shows every flag supported by your Cargo version.

A single file works too. Try `danger run hello.rs`, `danger check lib.rs --json`, or `danger test hello.rs`. For both a Cargo workspace and a single file, an agent can read `outcome: "type_checked"` or the compiler diagnostics from one JSON result. Checking schedules requires a model or the optional MIR explorer.

For a larger example, [build gzippy and check its scheduler](docs/gzippy-port.md#run-the-current-port). One command runs 21 checks on slot reuse, worker priority and handoff between the decoder and writer.

## Give your agent a reproducible task

> Model the part of the queue that hands a slot from producer to consumer. Keep the model small. Add an invariant that a slot can’t be consumed twice and an intentionally broken variant that violates it. Show me the failing schedule, the fix, and what the model leaves out.

```sh
danger test counter.dg --list --json
danger test counter.dg --json
danger check counter.dg --variant racy --json
```

The first command lists cases without running them. Each case includes a `replay` argument array. The second compares results with the file’s `expect` lines. The third returns a counterexample. A pass covers the model and bounds you ran. An incomplete search leaves the question open. See the [CLI guide](docs/cli.md) for exit codes, JSON fields, and CI examples.

## Already using Rattle?

Danger can find [Rattle](https://github.com/anthropics/rattle) on Linux when `rattle` on your `PATH` points into a built checkout. You can also point Danger at the checkout directly.

```sh
export RATTLE_SOURCES="$HOME/rattle/rattle"
danger doctor --backend rattle --probe
danger new --rattle my-worker
cd my-worker
danger run
danger check
```

Danger discovers Rattle projects with `src/main.rt` or `src/lib.rt`. Try `danger new --rattle --lib math` to start a library. In a project with both files, `danger check` explores the program and `danger check --lib` type-checks the library.

If your program imports another local Rattle crate, try `danger build --rattle-deps`. It reads [literal dependencies in `BUILD.bazel`](docs/backends.md#build-local-rattle-dependencies) without running Bazel. Use Bazel for multi-crate proofs.

For supported Rust code, try `danger build --backend rattle` or `danger check --explorer mir --bin server`. From a Mac, you can build and run on a [configured Linux host](docs/backends.md) with `danger run --on-host`.

The standard installer includes the local checker. Rattle supports a subset of Rust and needs its own toolchain. The [Danger fork of Rattle](rattle/) ([design & build notes](docs/rattle-fork.md)) lives directly in this repository and adds in-crate checking, weak-memory proofs, and native builds of [mixed Rust and Danger packages](examples/mixed_cargo). With a configured Rattle toolchain, Danger checks Cargo models in their parent crate. You can still choose `--explorer local` for self-contained modules.

## Contributing & Credits

Danger is a single-repo workspace: the Rust CLI and local checker live in [`crates/`](crates/) and the Danger fork of Rattle, AnTT, and `mir-llvm` lives in [`rattle/`](rattle/). See [CONTRIBUTING.md](CONTRIBUTING.md) to get a checkout building and tested in seconds.

- **Rattle, AnTT, and the formal x86 model:** built on Anthropic's [`anthropics/rattle`](https://github.com/anthropics/rattle) (Apache 2.0; see [`rattle/NOTICE`](rattle/NOTICE) and [`rattle/CHANGES.md`](rattle/CHANGES.md)).
- **ARM64 / Apple Silicon Rattle backend:** grateful to [xymoxy](https://github.com/xymoxy/rattle) for building the native ARM64 & macOS Rattle port and direct Mach-O / AArch64 backend we use, [bthnmrgz](https://github.com/bthnmrgz) for its ARM64 optimization passes, and [roscopeco](https://github.com/roscopeco/rattle/tree/arm64-verified) for the verified ARM64 Rattle work.


## Where to go next

- [Installation](docs/installation.md) covers Homebrew, Windows, shell completion, and building from a checkout.
- [Tutorial](docs/tutorial.md) walks through message loss, starvation, refinement, and memory ordering.
- [Backends](docs/backends.md) explains Linux targets, remote builds, and optional memory-safety proofs.
- [Language guide](docs/syntax-v3.md) describes what you can model. [Proofs](proofs/README.md) and [limitations](docs/power.md) explain what the results mean.
- [Rust compatibility](corpus/report.md) tracks how much Rust the optional compiler accepts.
