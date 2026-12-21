# Danger

`danger build` is a drop-in replacement for `cargo build`. It uses your installed Cargo and rustc for ordinary Rust projects. Danger also adds formal modeling and compiler backends built on [Rattle](https://github.com/anthropics/rattle).

Run `danger build --release --locked` from your workspace. Cargo reads the same manifests and configuration and writes to the usual target directory. To try the Rattle compiler explicitly, run `danger build . --backend rattle`. That path has separate toolchain requirements and supports a subset of Rust.

* Compiler guarantees eliminate wasted instructions
* Dev uses Rattle's instant build on x86
* Release Uses LLVM to compile to any architecture
* implements TLA+ and P-syntax in the language grammer
* `.dg` grammar is a superset of both Rattle and Rust grammars, accepting both

### Why we need it

In Rust, two threads can each use `AtomicU64::load` followed by `store` and
still lose an update. Both accesses are atomic but you have to manage the
concurrency at runtime. Danger gives the upfront concurrency guarantees that
you might expect from a language with a borrow checker.

Run `danger` on your exiting Rust repo, then ask your agent to port your Rust
program to Danger and see it get even faster and safer.

## Getting started

```sh
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash
```

Run `danger demo` to see the compiler catch a race condition.

## Native performance

### Danger vs Rattle vs rustc

Runtime benchmarks of a compiled program. Lower is better.

Danger compiled the checked `.dg` model through its rustc backend.
Rattle O3 and `rustc -O` compiled the same handwritten `.rs` for each row.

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


## Incremental adoption in Rust Cargo projects

You can adopt Danger one module at a time inside an existing Rust Cargo package. Place a `.dg`
module alongside your `.rs` files (for example `src/work_queue.dg`) and declare `mod work_queue;`
from Rust. Public functions keep their exact Rust signatures, and `aux`, `spec`, `refines`, and
`monitor` code erases completely from native release builds:

```sh
./danger test examples/mixed_cargo                           # checks every expect + TLA+ spec
./danger check examples/mixed_cargo                          # explores work_queue.dg directly
./danger check examples/mixed_cargo --spec WorkAccounting    # explores the TLA+ spec standalone
./danger build examples/mixed_cargo --backend llvm --release # compiles .rs + .dg to x86-64 native
./danger build Cargo.toml --backend llvm --release --verdict # full antt memory-safety verdict
./danger build Cargo.toml --backend llvm --release --verdict --trust-deps # boundary verdict + Trust Ledger
```

`danger build` and `danger run` also compile native Rattle programs (`.rt` files or crate
directories containing `src/main.rt` with sibling `.rt` modules and `proofs/`/`specs/` `.antt`
files) and standalone `.rs` files directly:

```sh
./danger build path/to/rattle_app                          # instant Rattle dev build
./danger build path/to/rattle_app --backend llvm --release # full antt verdict + verified LLVM release
./danger build hello.rs --backend llvm --release           # standalone Rust through Rattle + LLVM
```

See [examples/mixed_cargo](examples/mixed_cargo) for a complete working mixed `.rs` + `.dg` Cargo
project combining invariants, TLA+ `spec` + `refines`, and a P-style `hot state` liveness monitor.

## Verdicts

The single-file commands above use the reference prototype. The [Rattle fork](docs/rattle-fork.md)
provides multi-module `.dg` inside Cargo crates, TLA+ `spec`/`refines`/`--spec`, P-style monitors
(`hot`, `entry`, multi-monitor), and an MIR [explorer](docs/explorer.md) over the same MIR the
native build compiles.

On supported x86-64 builds, Rattle can also require a memory-safety proof before
linking. That check answers a different question from whether the queue delivers
every item. See [backends and proof assumptions](docs/backends.md) for setup and limits.

## Learn more

- [Tutorial](docs/tutorial.md) covers messages, fairness, refinement and memory ordering.
- [Paxos](examples/paxos.dg) checks agreement. [Termination detection](examples/termination.dg)
  checks when a distributed computation can safely stop.
- [Language guide](docs/syntax-v3.md) describes the design and prototype limitations.
- [Rust compatibility](corpus/report.md) tracks real crates accepted by the Rust dialect.
- [Design](DESIGN.md) and [proofs](proofs/README.md) explain the guarantees.
