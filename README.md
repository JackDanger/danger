# Danger

Danger lets you build your Rust project as usual and check the thread schedules that ordinary tests rarely hit. Give your agent a small model of a queue, lock, or protocol and an invariant to check. It can show you the exact steps that break the invariant, make a change, and replay the failing case.

**`danger build` is a drop-in replacement for `cargo build` in an ordinary Rust workspace.** It uses your installed Cargo and rustc, with your manifests, build scripts, flags, and target directory. You can start without changing a line of Rust.

## Getting started

```sh
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash
```

## See a lost update

```sh
danger demo
danger demo --source
```

The demo runs two checkers compiled from the bundled [counter](bench/agent/counter/counter.dg). Two workers each increment twice. The atomic increment reaches four. Splitting it into a load and a store lets both workers read the same number and overwrite one another. The demo shows the source lines and the four steps that lose the update. It runs offline, even without Rust.

Save a copy to edit, then run the checks yourself.

```sh
danger example counter -o counter.dg
danger test counter.dg
danger check counter.dg --variant racy
```

The test succeeds because the file declares both expected results. The last command deliberately exits with status 1 and prints the failing schedule. Try `danger run counter.dg --release` to run the native program with two million increments per worker.

## Use your Rust code

```sh
danger build --release --locked
danger check --workspace --all-targets
danger test --workspace
danger run --bin server -- --help
```

A single file works too. Try `danger run hello.rs`, `danger check lib.rs --lib`, or `danger test hello.rs`. A normal Rust check asks the compiler for type errors. Checking schedules requires a model or the optional MIR explorer.

## Give your agent a reproducible task

> Model the part of the queue that hands a slot from producer to consumer. Keep the model small. Add an invariant that a slot can’t be consumed twice and an intentionally broken variant that violates it. Show me the failing schedule, the fix, and what the model leaves out.

```sh
danger test counter.dg --list --json
danger test counter.dg --json
danger check counter.dg --variant racy --json
```

The first command lists cases without running them. Each case includes a `replay` argument array. The second compares results with the file’s `expect` lines. The third returns a counterexample. A pass covers the model and bounds you ran. An incomplete search leaves the question open. See the [CLI guide](docs/cli.md) for exit codes, JSON fields, and CI examples.

## Already using Rattle?

Point Danger at an existing [Rattle](https://github.com/anthropics/rattle) build on Linux.

```sh
export RATTLE_SOURCES="$HOME/rattle/rattle"
danger doctor --backend rattle --probe
danger build path/to/app
danger check path/to/app/src/main.rt
```

A directory containing `src/main.rt` selects Rattle. For supported Rust code, try `danger build --backend rattle` or `danger check --explorer mir --bin server`. From a Mac, you can build and run on a [configured Linux host](docs/backends.md) with `danger run path/to/app --on-host`.

The standard installer includes the local checker. Rattle supports a subset of Rust and needs its own toolchain. The [Danger fork](docs/rattle-fork.md) adds in-crate checking and native builds of [mixed Rust and Danger packages](examples/mixed_cargo). For self-contained `.dg` models in a Cargo package, `danger test --explorer local` checks each module in isolation with your local Rust tools.

## Native performance

Median **milliseconds per run**, including process startup. Lower is faster. Danger compiled each checked `.dg` program through its rustc backend. Rattle O3 and `rustc -O` compiled the same handwritten `.rs` baseline. These results measure the programs after compilation. Plain Cargo builds still produce Cargo’s usual binaries.

| Workload | Intel Danger | Rattle | rustc | AMD Danger | Rattle | rustc |
|---|---:|---:|---:|---:|---:|---:|
| Shared counter | _0.79_ | 57.20 | 45.77 | _1.16_ | 42.89 | 42.12 |
| Peterson’s lock | _34.04_ | 39.38 | 50.98 | _19.69_ | 27.81 | 34.73 |
| Single-slot handoff | _28.11_ | 28.78 | 39.21 | _23.18_ | 23.24 | 36.94 |
| Fixed-input checksum | _0.78_ | 34.81 | 35.21 | _1.14_ | 26.50 | 27.63 |
| Self-delivery | _4.59_ | 9.92 | 12.31 | _7.91_ | 11.21 | 14.60 |
| Two-thread stream | _1.71_ | 5.00 | 5.08 | _2.67_ | 4.99 | 10.76 |
| Single-owner mutex | _0.73_ | 24.83 | 25.07 | _1.12_ | 22.79 | 24.31 |
| [Eight workers, runtime inputs](bench/agent/blocks/README.md) | — | — | — | _24.20_ | 83.18 | 85.08 |

The first seven rows use 101 measured runs on each host. The last row uses eight physical cores on the AMD host. For the counter, Danger can combine increments whose intermediate values are unobserved. The checksum has fixed inputs and can be computed during compilation. The [eight-worker case](bench/agent/blocks/README.md) assigns work at runtime. These optimizations depend on the program. See the [method and raw samples](bench/README.md) for variation across runs and the costs excluded here.

## Where to go next

- [Installation](docs/installation.md) covers Homebrew, Windows, shell completion, and building from a checkout.
- [Tutorial](docs/tutorial.md) walks through message loss, starvation, refinement, and memory ordering.
- [Backends](docs/backends.md) explains Linux targets, remote builds, and optional memory-safety proofs.
- [Language guide](docs/syntax-v3.md) describes what you can model. [Proofs](proofs/README.md) and [limitations](docs/power.md) explain what the results mean.
- [Rust compatibility](corpus/report.md) tracks how much Rust the optional compiler accepts.
