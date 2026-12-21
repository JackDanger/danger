# Danger

A drop-in replacement for Rust, built on Rattle, that adds formal modeling for safety and speed.

* The compiler can remove repeated locking when it proves a single worker owns the lock
* Provably unreachable states are not checked at runtime
* Uses Rattle's instant dev build on x86
* Uses LLVM to compile to any architecture
* implements TLA+ and P in the language grammer, which is a superset of both Rattle and Rust grammars
* All Rust files or Rattle source is valid Danger source, as are native .dg files

#### Why we need it

In Rust, two threads can each use `AtomicU64::load` followed by `store` and still lose
an update. Both accesses are atomic but you have to manage the concurrency at runtime.
Danger gives the upfront concurrency guarantees that you might expect from a
language with a borrow checker.

Run `danger build` on your Rust repo right now, then ask your agent to port
your Rust program to Danger and see it get even faster and safer.

## Getting started

```sh
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash
```

## Native performance

### Danger, Rattle and rustc on x86-64 Linux

Median elapsed milliseconds for a complete process, including startup. Lower is
better. Danger compiled the checked `.dg` model through its rustc backend.
Rattle O3 and rustc -O compiled the same handwritten `.rs` for each row.

| Workload | Intel Danger | Rattle | rustc | AMD Danger | Rattle | rustc |
|---|---:|---:|---:|---:|---:|---:|
| Shared counter | 0.79 | 57.20 | 45.77 | 1.16 | 42.89 | 42.12 |
| Peterson’s lock | 34.04 | 39.38 | 50.98 | 19.69 | 27.81 | 34.73 |
| Single-slot handoff | 28.11 | 28.78 | 39.21 | 23.18 | 23.24 | 36.94 |
| Fixed-input checksum | 0.78 | 34.81 | 35.21 | 1.14 | 26.50 | 27.63 |
| Self-delivery | 4.59 | 9.92 | 12.31 | 7.91 | 11.21 | 14.60 |
| Two-thread stream | 1.71 | 5.00 | 5.08 | 2.67 | 4.99 | 10.76 |
| Single-owner mutex | 0.73 | 24.83 | 25.07 | 1.12 | 22.79 | 24.31 |
| [Eight workers, runtime inputs](bench/agent/blocks/README.md) | — | — | — | 24.20 | 83.18 | 85.08 |

The same 21 binaries ran for 101 shuffled rounds on each shared host, an
Intel i9-14900K and an AMD EPYC 7282. Danger had the lowest median in each
row. The AMD handoff difference was only 0.3%, effectively a tie.
## See a lost update

Run `danger demo` after [installation](docs/installation.md) to check both
versions of the [shared counter](bench/agent/counter/counter.dg). To see
the failing schedule, use the command the demo prints. With the default
shell installer on macOS or Linux, the following deliberately exits with
status 1.

```sh
counter="$HOME/.danger/current/lib/danger/examples/counter.dg"
danger check "$counter" --variant racy
```

The model gives each of two workers two increments. Here's what the checker found
in 12 steps, with the loop bookkeeping omitted.

| Worker | Action | Counter |
|---|---|---:|
| 0 | Completes its first increment | 1 |
| 0 | Reads 1 for its second increment | 1 |
| 1 | Reads 1 for its first increment | 1 |
| 0 | Writes 2 | 2 |
| 1 | Writes 2 using its stale read | 2 |
| 1 | Completes its second increment | 3 |

The rule `nothing_lost` requires **4** when both workers finish. The fix is the
equivalent of Rust's `fetch_add`. The example keeps both versions so the agent can
check that the rule still catches the original mistake.

```sh
danger check "$counter"
danger test "$counter"
danger run "$counter" --release --backend rustc
```

- **Check** explores all 35 reachable states of the fixed model and reports `PASS`.
- **Test** checks the file's `expect` lines in both coarse and fine step modes. It fails
  if the fixed version breaks **or if the broken version stops failing as expected**.
- **Run** uses the native parameters. Here each worker increments two million times.
  The final count is four million.

## What to ask your agent

> Review the queue change for lost or duplicate deliveries. Model the smallest case
> that can wrap a slot, with two producers and one consumer. State the delivery
> invariant. Keep the old behavior as a failing variant. Run both versions and
> report the shortest failing schedule, the fix, the model bounds and the verdicts.
> Tell me which parts of the Rust implementation the model leaves out.

For a starting point, give the agent [the bounded queue](examples/mpmc_queue.dg).
For a lock, try [Peterson's algorithm](examples/peterson.dg). Its broken variant
reverses two stores. Danger finds an 11-step trace where both workers enter the
critical section. The fixed version also checks that each worker eventually gets in
under the model's fairness assumptions.

**Read a pass in context.** A pass covers the properties, parameters and scheduling
rules of the model. When the agent translates an existing Rust or Go implementation,
the translation is an assumption to review. A state limit or an incomplete exploration
leaves the question open. Ask for the actual verdict and the exact command.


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
