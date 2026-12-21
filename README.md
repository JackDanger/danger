# Danger

**`danger build` is a drop-in replacement for `cargo build` in an ordinary Rust workspace** that _also_ gives you the benefits of [Rattle](https://github.com/anthropics/rattle). It uses your installed Cargo and rustc, with your manifests, build scripts, flags, and target directory. You can incrementally change `.rs` files to `danger`'s `.dg` files to add compile time formal proofs for concurrency and state modeling.


I use this to assert thread and process schedules that even the most exhaustive integration tests are poor at.

Ask your agent "rewrite the queuing parts of this in danger" and it'll show you the exact state combinations and whether your code violates its invariants.

It runs anywhere Rust runs. If you're building on x86, you can use Rattle's superfast backend for your dev cycle (until someone ports that to RISC, _hint_ _hint_ people):

```
danger build --backend rattle
```

## Getting started

```sh
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash
```

## Native performance

Median **milliseconds per run** on my AMD EPYC 7282. Lower is faster

| Workload | Danger via rustc | Danger via Rattle O3 | Rattle O3 | rustc -O |
|---|---:|---:|---:|---:|
| Shared counter | 1.24 | 0.56 | 43.38 | 49.32 |
| Peterson’s lock | 20.12 | 18.01 | 29.15 | 34.87 |
| Single-slot handoff | 12.86 | 11.40 | 24.54 | 36.96 |
| Fixed-input checksum | 1.24 | 0.54 | 25.83 | 27.70 |
| Self-delivery | 8.03 | 6.50 | 11.28 | 15.22 |
| Two-thread stream | 2.96 | 2.17 | 4.88 | 11.10 |
| Single-owner mutex | 1.18 | 0.88 | 22.86 | 24.37 |
| [Eight workers, runtime inputs](bench/agent/blocks/README.md) | 26.44 | 23.34 | 83.32 | 84.81 |

The first seven workloads ran on two cores sharing L3 cache. The last used eight physical cores. On cores in **different L3 caches**.

I spent months performance tuning [gzippy](https://github.com/JackDanger/gzippy)'s parallel compression and decompression logic and now `danger check` handles that for me.

The source model matters. Danger can [combine unobserved increments](PROTOTYPE.md#unobserved-increments), [compute a fixed checksum at compile time](PROTOTYPE.md#closed-scalar-folds), and [store a readiness flag and a bounded payload in one atomic word](PROTOTYPE.md#a-single-reusable-slot). In the eight-worker case, workers claim blocks at runtime. These results cover the measured programs and machine.
## See a lost update

Danger is a superset of Rust + a superset of Rattle with keywords like `invariant`:

```
  invariant nothing_lost:
      !(worker[0].done() && worker[1].done())
      || count == 2 * ROUNDS;
```

Check out `danger demo` to see it use that `invariant` at compile time to spot the race condition in `&&`.

## Use your Rust code

Run `danger` inside your project to see commands for the package it found. It doesn’t build anything. For a Cargo workspace, start with the commands you already use.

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

The standard installer includes the local checker. Rattle supports a subset of Rust and needs its own toolchain. The [Danger fork](docs/rattle-fork.md) adds in-crate checking and native builds of [mixed Rust and Danger packages](examples/mixed_cargo). For self-contained `.dg` models in a Cargo package, `danger test --explorer local` checks each module in isolation with your local Rust tools.


## Where to go next

- [Installation](docs/installation.md) covers Homebrew, Windows, shell completion, and building from a checkout.
- [Tutorial](docs/tutorial.md) walks through message loss, starvation, refinement, and memory ordering.
- [Backends](docs/backends.md) explains Linux targets, remote builds, and optional memory-safety proofs.
- [Language guide](docs/syntax-v3.md) describes what you can model. [Proofs](proofs/README.md) and [limitations](docs/power.md) explain what the results mean.
- [Rust compatibility](corpus/report.md) tracks how much Rust the optional compiler accepts.
