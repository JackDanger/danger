# Danger

Danger is a design for a Rust-like systems language whose specification includes the formal
modeling of **TLA+** (state machines, invariants, temporal logic, fairness, refinement) and the **P
language** (communicating state machines, message passing, systematic exploration of the real
implementation). Its other goals are Rust's compile-time guarantees, Rust's runtime performance,
and the compile speed of Anthropic's [Rattle](https://github.com/anthropics/rattle).

**The program you ship is the model you checked.** Every Danger program has two meanings defined
together in the spec: what the binary does on real threads, and a TLA+-style transition system
derived from the same code. `danger check` explores the second one. There is no separate `.tla`
file to drift out of date and no hand-written P harness.

## Status: prototype and final

Danger is pre-release. Two implementations exist, and this README says which one each command
uses.

| | What it is | Status |
|---|---|---|
| **The prototype**, `danger` (`crates/dangerc`, `crates/danger-rt`) | Lowers a `.dg` file to two Rust programs: a native one, which rustc or the fork compiles, and a model, which `danger check` explores exhaustively. | Works for every example. It is the reference that the fork is measured against, and it is retired once the fork passes its gates. |
| **The fork**, `danger-fork` and `rattle` ([docs/rattle-fork.md](docs/rattle-fork.md)) | A fork of Rattle that reads `.dg` files itself: a proved parser, a native lowering, and an explorer over the same MIR the native build runs. | Danger's final form, unfinished. Its explorer is bounded by preemptions, so a correct program ends `INCOMPLETE`, not `PASS`; refinement, specs and strong fairness are not ported yet ([docs/explorer.md](docs/explorer.md)). |
| **Release verdicts**, `danger build --release` with `rattle`, `rattle-o3` or `llvm` | Rattle proves the native program memory-safe before it links. | Works today, on x86-64, for the native Rust the prototype emits. |
| **The language**, grammar v3 ([docs/syntax-v3.md](docs/syntax-v3.md)) | The design. | Final in intent. Its section "The prototype" lists what `danger` implements differently and its limits. |

## Getting started

This takes about ten minutes: install, write a program with a race, watch `danger check` find it,
fix it, and build it.

### 1. Install

You need Linux on x86-64 or AArch64, and Rust's `cargo` and `rustc` ([rustup.rs](https://rustup.rs)),
which `danger check` uses to compile each model.

**From a release archive.** `install.sh` downloads the archive for your machine, checks its
SHA-256 against the release's `SHA256SUMS`, and unpacks it into `~/.danger`:

```
./install.sh --go-ahead
export PATH="$HOME/.danger/bin:$PATH"
danger --help
```

Danger has no public release yet, so `install.sh` runs only with `--go-ahead`, which says the
maintainer gave you one. Given an archive and its `SHA256SUMS` directly, install them with
`./install.sh --go-ahead --archive danger-VERSION-TARGET.tar.gz --sums SHA256SUMS`.

The x86-64 archive includes the fork's prebuilt toolchain: the trusted compiler, its proof kits,
the standard library in debug and release modes, and `tools/mir-llvm` with its runtime. With it
you skip the fork's bootstrap and Bazel. The AArch64 archive has `danger` and the runtime, which
check programs and build them with rustc. An AArch64 build of the fork's compiler, which would
give that archive the toolchain too, is designed in [docs/aarch64-host.md](docs/aarch64-host.md)
and not built yet.

**From a checkout.** `./danger` in the checkout's top directory builds the prototype with Cargo
on first use and runs it:

```
git clone https://github.com/JackDanger/danger.git
danger/danger --help
```

A checkout has no fork toolchain. Its `rattle`, `rattle-o3` and `llvm` back ends run on a build
host that `DANGER_BUILD_HOST` names (see [Back ends](#back-ends)), or on a toolchain from the
x86-64 archive that `DANGER_TOOLCHAIN` names.

What each command needs:

| Command | Needs |
|---|---|
| `danger check`, `danger test` | cargo and rustc |
| `danger build`, `danger run` with `--backend rustc` (the default) | rustc |
| `--backend rattle` or `rattle-o3` | the x86-64 toolchain |
| `--backend llvm` | the x86-64 toolchain, `clang-19` and `ld.lld` (Debian and Ubuntu: `clang-19 lld-19`) |
| running an `--target aarch64` build on x86-64 | `qemu-aarch64` (`qemu-user`) |
| `danger-fork` | the x86-64 toolchain |

### 2. Write a program

Save this as `counter.dg`. Two workers each add one to a shared counter, and an invariant says
that once both are done, the counter is 2:

```
shared count: u64 = 0;

proc worker[i in 0..2] {
    let seen: u64 = load count;
    store count = seen + 1;
}

invariant nothing_lost: !(worker[0].done() && worker[1].done()) || count == 2;
```

`shared` declares state the workers share; as a `u64` it is an atomic, read with `load` and
written with `store`. `proc worker[i in 0..2]` is two processes, each a thread when the program
runs natively. The `invariant` must hold in every state the program can reach.

### 3. Check it

```
danger check counter.dg
```

The check fails with ``INVARIANT VIOLATED: `nothing_lost` ``, then prints a shortest trace to the
failure: the initial state, then each step's process, the statement it moved from and to, and
each variable it changed, as `old -> new`. In this one both workers load 0 before either stores,
so both store 1 and one update is lost. The last lines are `RESULT: FAIL` and what to do next, and
the exit status is 1.

### 4. Fix it

Replace the two lines in the worker with one atomic read-modify-write:

```
proc worker[i in 0..2] {
    fetch count += 1;
}
```

```
danger check counter.dg
```

Now it ends `RESULT: PASS`, after exploring every interleaving of the two workers.

### 5. Keep the bug as a variant, and state what you expect

A `variant` keeps a bug in the file, off unless selected. `expect` lines record each variant's
verdict, and `danger test` checks all of them:

```
variant racy;

shared count: u64 = 0;

proc worker[i in 0..2] {
    if racy {
        let seen: u64 = load count;
        store count = seen + 1;
    } else {
        fetch count += 1;
    }
}

invariant nothing_lost: !(worker[0].done() && worker[1].done()) || count == 2;

expect [] => pass;
expect [racy] => violates nothing_lost;
```

```
danger check counter.dg --variant racy
danger test counter.dg
```

`danger test` runs each expectation twice, once with sends and unlocks joined to the step before
them and once with `--fine`, where each is its own step, and both must agree.

### 6. Build and run it

```
danger run counter.dg                                   # rustc, then runs it on two threads
danger build counter.dg --release                       # rustc -O; prints the executable's path
danger build counter.dg --backend rattle-o3 --release   # the fork's back end, with a verdict
danger build counter.dg --backend llvm --release        # mir-llvm and clang-19, with a verdict
```

Native builds erase what only the model needs. A release build with `rattle`, `rattle-o3` or
`llvm` carries a **verdict**: before it links, Rattle proves the program memory-safe, or the build
fails ([Verdicts](#verdicts)). `--unproved` skips the proof.

### 7. The fork path

With the x86-64 archive, `danger-fork` runs the fork on the `.dg` file directly, with no Rust in
between:

```
danger-fork check counter.dg --variant racy     # FAIL, with a trace
danger-fork check counter.dg                    # INCOMPLETE: nothing fails within 2 preemptions
danger-fork build counter.dg --backend rattle-o3
```

`danger-fork check` explores runs with at most `--preemptions` switches away from a thread that
could go on (default 2). Within that bound a bug is a `FAIL`; a correct program ends `INCOMPLETE`,
because runs past the bound were not explored. `--unbounded` lifts it.

### Next

[docs/tutorial.md](docs/tutorial.md) teaches the rest of the language on five of the examples:
mailboxes, machines and monitors, leads-to properties and fairness, refinement of a spec, and
memory orderings, with what each verdict establishes. `danger --help` lists every command and
option. When a check fails, the output names the property, says what kind of failure it is, and
prints the trace.

## What is in this repository

| | |
|---|---|
| [docs/tutorial.md](docs/tutorial.md) | The tutorial. |
| [DESIGN.md](DESIGN.md) | The language design. Section 2 gives the step semantics, the mover table and the reduction theorem, section 3 the language layers, section 6 the compile-time architecture. |
| [docs/power.md](docs/power.md) | Whether Danger is more powerful than Rust and Rattle, part by part: what is proved, what a script reruns, and where the answer is still no. |
| [docs/design-review.md](docs/design-review.md) | A critical review of design v1 by Claude Fable 5.2. It found real soundness bugs, and the design and the prototype were both changed to fix them. |
| [docs/syntax-v3.md](docs/syntax-v3.md) | Grammar v3, the language the prototype implements: processes, P-style machines with typed mailboxes and linear messages, operations as expressions with the five memory orderings, leveled locks, contracts, invariants, temporal properties, TLA+-style specs and refinement, monitors, and in-file expectations. Its section "The prototype" says what `dangerc` implements and checks differently. |
| [docs/syntax.md](docs/syntax.md) | Grammar v2, superseded by v3. Fable's review of its first draft is in [docs/syntax-review.md](docs/syntax-review.md). |
| [PROTOTYPE.md](PROTOTYPE.md) | What is particular to the prototype: commands, lowering, limits and checker output. |
| [docs/rattle-fork.md](docs/rattle-fork.md) | The plan: Danger as a fork of Rattle ([JackDanger/danger-rattle](https://github.com/JackDanger/danger-rattle)), keeping Rattle's back ends byte-identical and building the model checker from Rattle's MIR interpreter. |
| [docs/roadmap.md](docs/roadmap.md) | The fallback: a standalone compiler on LLVM. |
| `crates/dangerc` | The prototype compiler (the `danger` command). |
| `crates/danger-rt` | The native runtime and the model checker. |
| `scripts/` | `verify.sh` checks every example's expectations; `backends.sh` runs every example on every back end; `rattle-build.sh` builds with the Rattle fork; `fork.sh` is `danger-fork`; `release.sh` makes the release archives. |
| `install.sh` | Installs a release archive. |
| [docs/publishing.md](docs/publishing.md) | The decisions to make before Danger goes public. |
| `examples/` | Concurrent programs, each with bugs injected behind variants and the expected verdicts stated in the file. |

## What the prototype is, honestly

`dangerc` implements the modeling half of the design for real. It parses `.dg` files and enforces
Danger's own static rules:

* shared state only through atomic operations or a named lock guard;
* no `aux`-to-real information flow;
* linear messages, and lock levels that rule out lock-order deadlock;
* valid memory orderings, with programs that use weak ones checked for robustness.

From each program it emits two Rust programs:

* **native**: every process becomes an ordinary function on an OS thread. Atomics are `std` atomics
  with the orderings written in the source, locks are `std` mutexes, and `aux` code is erased.
* **model**: every process becomes a resumable state machine. Step boundaries are placed by the
  Lipton mover rule. The explorer in `danger-rt` checks the result exhaustively.

`rustc` type-checks and borrow-checks both, so the memory-safety guarantees are Rust's own, not
an imitation. The native program also compiles unchanged with the Rattle fork, through Rattle's
own back end and through the LLVM one (see [Back ends](#back-ends)). What the prototype does **not** have is Danger's own compiler back end. The
design's compile-speed architecture (section 6: Swift-style polymorphic generics in debug,
function-granularity incremental queries, a copy-and-patch back end, the modeling firewall) is a
design, not something built here. Measured today: the Danger front end takes 0.1–0.3 ms per
example, and rustc then takes 0.2–0.6 s.

## The six programs

Each file ends with `expect` declarations that state the verdict for every variant, and
`danger test` checks them. It runs each variant in the default atomicity and again with `--fine`,
where every send and unlock is its own transition, and both modes must give the expected verdict.
That agreement is the prototype's empirical check that its reduction is sound.

| Program | What is checked | Correct version | Injected bug: what the checker finds |
|---|---|---|---|
| [mpmc_queue.dg](examples/mpmc_queue.dg): Vyukov's bounded MPMC queue, the algorithm under crossbeam's `ArrayQueue` | Linearizability with `aux` state: no item lost, duplicated or torn; per-producer FIFO; "empty" only when no completed enqueue is pending. The payload slots are `relaxed`, and the checker shows the program robust. | **Original Vyukov fails.** In 12 steps: producer 0 claims slot 0, producer 1 claims and publishes slot 1, then `try_dequeue` reports empty although producer 1's enqueue has returned. Crossbeam's fix passes over 110,562 states, including the liveness property `consumer_finishes` and the robustness test. | `publish_first`: storing the sequence number before the item gives a torn read in 10 steps |
| [paxos.dg](examples/paxos.dg): single-decree Paxos with 3 acceptors and 2 proposers. Proposers time out at any moment and retry at higher ballots; links interleave arbitrarily. | `agreement` invariant, plus **refinement to TLA+'s `Consensus` spec**, written in the file as a `spec` with a fair `decide` action and checked on every transition. Acceptors are P-style `machine`s; proposers use selective `receive` with guards and timeouts. | Passes over **4,725,817 states** (24 s). With `--fine`, the same pass covers 20,132,271 states (106 s). | `propose_own` (ignore the promises' values): 16 steps. `first_promise` (adopt the first promised value, not the highest-ballot one): 25 steps, found in 8 s. In that trace 100 is accepted by one acceptor at ballot 1, 101 is chosen at ballot 2, and the retry at ballot 3 hears about 100 first and gets it chosen as well. |
| [termination.dg](examples/termination.dg): Safra's termination detection (Dijkstra, EWD998) on a 3-node ring, with work messages and a budget in shared memory | Safety (`no_false_alarm`) and **liveness** (`detected`: quiescence leads to announcement) | Both hold, over 114,707 states | `no_blacken`: false alarm in 13 steps. `no_counters`: false alarm in 9 steps. `never_whiten`: liveness fails, shown as a lasso in which the token circles forever. |
| [epoch_reclamation.dg](examples/epoch_reclamation.dg): epoch-based memory reclamation (crossbeam-epoch's scheme), modeled at the `unsafe` level | No use after free: an `aux` generation counter per slot catches any reader that touches a slot after it was freed or reused | Passes, with liveness, over 194,053 states | `lag_one`: free one epoch early, 19 steps. `load_before_pin`: read `head` before announcing the pin, 27 steps. `skip_stale`: advance past a stale pin, 27 steps. |
| [alternating_bit.dg](examples/alternating_bit.dg): the alternating bit protocol over links that both lose and duplicate messages | A P-style `monitor` that observes `announce`d deliveries and asserts exactly-once, in-order delivery; the sender checks, in `aux` code reading the monitor, that finishing means every item arrived | Passes over 1,526 states, with every loss and duplicate explored | `ignore_bit`: a retransmission is delivered twice. `any_ack`: in 6 steps, a duplicated ack for item 1 is taken as the ack for item 2, which is lost |
| [peterson.dg](examples/peterson.dg): Peterson's two-process mutual exclusion on `seqcst` atomics | `mutual_exclusion` invariant, and **liveness**: each worker that leaves `idle` reaches the critical section | Both hold, over 74 states | `bug`: yielding the turn before raising the flag lets both workers in |

Run any of them:

```
./danger test  examples/termination.dg          # every expectation, both atomicity modes
./danger check examples/paxos.dg --variant first_promise
./danger check examples/paxos.dg --spec Consensus
./danger run   examples/epoch_reclamation.dg
scripts/verify.sh            # every example (about 4 minutes, mostly Paxos)
scripts/verify.sh --quick    # skips the exhaustive Paxos pass; CI runs this
```

### Why these would be hard anywhere else

* **Tests and fuzzing** rarely hit bugs like these, because each needs one specific interleaving
  among millions. The Paxos `first_promise` bug needs three ballots, a value accepted by a single
  acceptor, a promise order and a timeout, all lined up. Exhaustive search finds a shortest trace.
* **TLA+** would find them in a hand-written spec of the algorithm, not in the code. Danger's model
  *is* the code: the `native` binary and the checked model come from the same source, and `rustc`
  checks both.
* **loom** explores real Rust code too, but it cannot do liveness, refinement mappings or message
  passing. It also has to split at every atomic access, because Rust code can't prove which
  accesses are shared. Danger's type rules guarantee that shared state is reachable only through
  modeled operations, which is what justifies merging local code into larger steps.
* **P** checks message passing but has no shared memory, no refinement mappings and no
  borrow checker. The termination example mixes both kinds of concurrency: messages carry the
  work, and an atomic budget in shared memory bounds it.
* **Liveness** needed both fairness kinds. The first liveness run of the correct Safra algorithm
  reported a violation: node 0 kept taking the token while a work message sat behind it forever.
  Weak fairness per process allows that. The checker now treats receiving from each sender as
  strongly fair, as a real FIFO network is, and the correct algorithm passes.

## Native performance

Danger's native output is the code a person would write: straight-line Rust over `std` atomics,
with `aux` state erased. [bench/mpmc_handwritten.rs](bench/mpmc_handwritten.rs) is the same queue
written by hand with every access `SeqCst`. Both run 2 producers and 1 consumer moving 4M items,
5 runs each on this machine, sorted. Danger's build is the v3 example with `crossbeam_fix`, so its
slots are `relaxed` and its positions are on separate cache lines:

| | runs (ms) |
|---|---|
| hand-written Rust, all `SeqCst` | 505, 554, 560, 573, 591 |
| Danger native | 480, 485, 561, 597, 622 |

The two are indistinguishable within noise on x86-64, where a `relaxed` store and a `SeqCst` load
compile to the same instructions as before; the gain from `relaxed` is on weakly ordered hardware.
The ordering rules are in [docs/syntax-v3.md](docs/syntax-v3.md#atomics-and-memory-orderings).

## Back ends

The native program is one Rust file: the generated code, with `danger-rt`'s native runtime
spliced in as a module. rustc and the [Rattle fork](docs/rattle-fork.md) compile that same file,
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
[scripts/rattle-build.sh](scripts/rattle-build.sh), whose `--help` lists the paths it reads on the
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
[docs/llvm-backend.md](docs/llvm-backend.md#benchmark-the-f2-gate), the queue is bound by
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

- **How:** [scripts/rattle-verdict.sh](scripts/rattle-verdict.sh) runs Bazel's steps for a
  program, `bodies`, `theorem` and `verdict`, within 10 minutes under `DANGER_LIMIT`
  (default `timeout`): a verdict fits in 2 GB. A `.rs` file has no contracts; its `proofs/Lib.antt` only
  makes Rattle's `auto` the default tactic, which closes the range goals of the shifts that
  `--release` masks.
- **Against what:** [scripts/rattle-proof-kit.sh](scripts/rattle-proof-kit.sh), run on the host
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
  ([llvm-backend.md](docs/llvm-backend.md)).
- **LLVM:** `rattle-verdict.sh --llvm` has the verdict write the MIR it verified (`--mir`), and
  `tools/mir-llvm/compile.sh --verified` compiles that file alone, after checking its SHA-256; a
  function mir-llvm would stub fails the build. Its alias facts come from `.references` that the
  kit's compiler writes for the program and, in the kit, for the library, whose sources a kit
  accepts only if they rebuild the proved interfaces and bodies byte for byte. Each build keeps the
  verified MIR, its axioms and every tool's SHA-256 in `DANGER_FORK_ROOT/verdicts/<SHA-256 of the
  MIR>` on the host. 3 to 6 s of proof and 2 s of compiling; at load 10, 11 interleaved rounds, medians:
  `alias_kernel` 308.8 ms with a verdict, 309.6 ms without, 689.9 ms under `rustc -O`;
  `mpmc_handwritten` 536.0, 533.6 and 572.1 ms. What it trusts beyond a Rattle verdict is in
  [docs/power.md](docs/power.md), "No guarantee lost".
- **Overflow:** a release build wraps as `rustc -O`'s does, in the library too: integer `sum`
  and `product` step through Rust-dialect `+` and `*`, and 128-bit `*` wraps in place.
  `scripts/release-wrap.sh` overflows each at every width under Rattle O3 and LLVM verdict builds
  and checks that the output equals `rustc -O`'s.
- **Not covered:** `rustc` and AArch64 builds, which get no verdict; `--unproved` builds.

## How the design changed under review

Claude Fable reviewed design v1 critically and found, among other things:

* **Folding a `send` into the preceding step is unsound** when each receiver has a single FIFO
  mailbox, because two senders' messages to the same queue don't commute. The prototype now
  models mailboxes as FIFO per sender (where a send is a left mover) and has `--fine` mode.
* **`R* N? L*` steps can hide lock-order deadlocks.** A blocking operation must begin its step.
* **Observers** (`try_lock` and similar) destroy mover-ness, and silently treating `Relaxed`
  atomics as SeqCst is unsound. Neither is in v1. v3 has `relaxed`, and the checker refuses a
  program whose weak accesses race instead of treating them as `SeqCst`.

The full ranked list, with open questions, is in [docs/design-review.md](docs/design-review.md).
