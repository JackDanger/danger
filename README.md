# Danger

A formal model-checking language that's backwards-compatible with both Rust and Rattle, with a compiler that can use the model to remove synchronization.

* Uses Rattle's instant dev build on x86
* Uses LLVM to compile to any architecture
* implements TLA+ and P in the language grammer, which is a superset of both Rattle and Rust grammars
* All Rust files or Rattle source is valid Danger source, as are native .dg files
* The compiler can remove repeated locking when it proves a single worker owns the lock

#### Why we need it

In Rust, two threads can each use `AtomicU64::load` followed by `store` and still lose
an update. Both accesses are atomic but you have to manage the concurrency at runtime.
Danger gives the upfront concurrency guarantees that you expect from a language with a
borrow checker.

Run `danger build` on your Rust repo right now, then ask your agent to port
your Rust program to Danger and see it get faster and safer.

## Getting started

```sh
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash
```

## See a lost update

The [installer](docs/installation.md) runs a compiled demo and prints the
location of the [shared counter](bench/agent/counter/counter.dg). In a new
terminal on macOS or Linux, try the broken variant. It deliberately exits
with status 1.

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

## Native performance

### Danger, Rattle and rustc on x86-64 Linux

Median elapsed milliseconds for a complete process, including startup. Lower is
better. Danger compiled the checked `.dg` model through its rustc backend.
Rattle O3 and rustc -O compiled the same handwritten `.rs` for each row.

| Workload | Danger | Rattle | rustc |
|---|---:|---:|---:|
| Shared counter | 44.62 | 57.28 | 44.74 |
| Peterson’s lock | 32.42 | 41.37 | 51.75 |
| Single-slot handoff | 27.27 | 28.92 | 39.53 |
| Parallel checksum | 35.23 | 34.81 | 35.20 |
| Self-delivery | 4.59 | 9.92 | 12.32 |
| Two-thread stream | 4.81 | 5.08 | 5.11 |
| Single-owner mutex | 0.72 | 24.81 | 25.07 |

The largest gain came from moving a single owner's lock outside a loop,
which let LLVM simplify the loop itself. For the stream, Danger could tell
that every receive takes the oldest message. Switching to a standard channel
cut the median from 11.34 ms to 4.81 ms across runs. A single x86 pause
after a failed poll brought Peterson’s lock down from 55.04 to 32.42 ms.
The checksum still trails Rattle by 1.22%. The counter ranking changed in a
repeat run.

These are 61 shuffled rounds on four efficiency cores of a shared i9-14900K.
Small differences can change between runs. See [samples and reproduction
steps](bench/README.md#linux-measurements).

### What the compiler can remove on Apple Silicon

Danger can see which processes use a lock and which messages a receiver
can skip. The compiler uses those facts to reduce synchronization while
the checker still explores the original operations.

| Workload | Earlier Danger | Optimized Danger | Rust with equivalent operations | Hand-tuned Rust |
|---|---:|---:|---:|---:|
| [2 million increments under a single-owner mutex](bench/native/ordinary_lock.dg) | 21.01 ms | **3.56 ms** | [21.03 ms](bench/native/ordinary_lock.rs) | 3.57 ms |
| [200,000 messages between two threads](bench/native/stream.dg) | 9.48 ms | **5.85 ms** | [6.10 ms](bench/native/stream.rs) | — |
| [200,000 messages sent to the same worker](bench/native/inbox.dg) | 14.97 ms | **11.31 ms** | [14.22 ms](bench/native/inbox.rs) | 11.46 ms |

The first loop takes the mutex once instead of two million times. That also
lets the optimizer simplify the arithmetic. The stream receiver drains a batch
under one lock. The last worker passes the message directly to its handler.
Manually moving the Rust lock outside the loop or replacing its channel with
a direct move achieved similar times. The stream result was close to Rust's
standard channel.

These are separate before-and-after comparisons on an Apple M1 Pro, with 100
timed processes per binary. See [compiler revisions, samples and reproduction
commands](bench/native/README.md). Lower median wall time is better.

### Go, Rust and Danger on shared atomics

| Work across two workers | Go | Rust | Danger |
|---|---:|---:|---:|
| 4 million increments of one shared counter | [90.33 ms](bench/agent/counter/counter.go) | [92.47 ms](bench/agent/counter/counter.rs) | [90.48 ms](bench/agent/counter/counter.dg) |
| 400,000 entries into an empty critical section using Peterson's algorithm | [29.34 ms](bench/agent/peterson/peterson.go) | [27.79 ms](bench/agent/peterson/peterson.rs) | [28.48 ms](examples/peterson.dg) |
| 200,000 values passed through a single slot, acknowledged one at a time | [30.71 ms](bench/agent/handoff/handoff.go) | [34.11 ms](bench/agent/handoff/handoff.rs) | [32.01 ms](bench/agent/handoff/handoff.dg) |
| 40 million hash steps split evenly, then one atomic addition per worker | [31.63 ms](bench/agent/checksum/checksum.go) | [30.85 ms](bench/agent/checksum/checksum.rs) | [30.93 ms](bench/agent/checksum/checksum.dg) |

Danger had lower medians than Rust on the counter and handoff and higher
medians on Peterson and hashing. The timing ranges overlap on all four.
These runs don't establish a consistent speed advantage.

The handoff makes the producer wait for the consumer on every item. The hash
workers run independently until they combine their results. All shared atomics
use sequential consistency. Danger's prototype emits Rust for this backend and
removes the model checks from the native program. For a literal `0..2`
worker range the CLI emits two spawn sites so rustc sees constant indices.
Programs without mailboxes or dormant workers skip the corresponding allocations.

Reproduce with `python3 bench/agent/run.py` from the repo root. The [runner](bench/agent/run.py)
checks the Danger expectations, builds once, shuffles all 12 binaries each round
and checks their output. After three warmups per binary, each [timed run](bench/agent/samples.csv)
starts a fresh process. Times include startup, worker creation and output.
They exclude compilation and model checking. The CSV rounds individual samples
to 0.01 ms after the runner computes the medians.

Measured on an Apple M1 Pro running macOS 27.2.1 arm64 with Go 1.26.3
(`go build`), Rust 1.100.1 (`rustc -O`) and Danger (`--release --backend rustc`).
Go uses two goroutines. Rust and Danger use two worker threads.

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
