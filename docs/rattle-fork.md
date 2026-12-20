# Danger on Rattle: the fork plan

Danger is built as a fork of Rattle: the private repo
[JackDanger/danger-rattle](https://github.com/JackDanger/danger-rattle), which tracks
`anthropics/rattle`. The fork keeps Rattle's front end, borrow checker, MIR, back ends, query engine
and proofs. It adds Danger's syntax ([syntax.md](syntax.md)), a library that gives the syntax its
native meaning, and an explorer that gives the same MIR its model meaning. A second back end, on LLVM, reads the
same MIR for release builds on any architecture; [syntax-v3.md](syntax-v3.md) sets the rules that
keep one meaning across back ends. The standalone LLVM path
in [roadmap.md](roadmap.md) is the fallback if the fork cannot be built or kept up.

Paths below are relative to `rattle/` in the fork.

## Build host

**Building Rattle needs a host with 32 GiB of memory, 12 cores and 100 GB of disk.**
- **Steps:** `bootstrap.sh` builds AnTT with Cargo, runs the AnTT reference front end (stage 1,
  about two hours), and then builds the full compiler twice, at dev and at O3. The two O3 builds
  must match byte for byte.
- **Memory:** resolving `std`'s names in stage 1 takes 17 GB whatever `JOB_MEMORY` says
  (`reference/stage0/README.md`), and the test suite needs 32 GiB.
- **Rebuilds:** once a `build/rattle` exists, `./bootstrap.sh build/rattle` rebuilds in about 45
  minutes. A host that keeps `build/rattle` is the whole development loop.
- **No shortcut:** the repo publishes no prebuilt compiler and no proof cache.

The fork's CI must run on that host, since nothing smaller can run the gate.

**The build host is CT 222, `danger-lang`, on diligence.**
- **Resources:** 16 cores, 36 GiB of memory, 100 GB of disk, Debian 13.
- **The checkout:** user `builder` owns it at `~/rattle`. The `fork` remote is the private repo,
  and rustup supplies the toolchain that `antt/rust-toolchain.toml` pins.
- **The bootstrap runs as a transient unit:**
  - `systemd-run --unit=rattle-bootstrap --uid=builder`, with `JOBS=5`, `MemoryHigh=30G` and
    `RuntimeMaxSec=14h`, logging to `~/bootstrap.log`.
  - The memory cap is below diligence's free memory, so the build slows under pressure instead of
    squeezing the node's other guests.
- **The network workaround:**
  - `lab-advmss.service` advertises an MSS of 1340 on the default route. Without it, TLS
    handshakes with GitHub stall after the client hello on the lab's egress path through neurotic.
  - Large records are lost on that path and path-MTU discovery does not recover them.

## Principles

1. **Never fork the back ends.**
   - All native meaning comes from desugaring into ordinary Rattle that calls a Danger library.
   - The 490k lines of `compiler/backend` stay byte-identical to upstream, so every upstream speed
     and correctness fix merges cleanly.
2. **Add Danger's syntax with contextual words, not keywords.**
   - New keywords would mean changing `KEYWORDS` and its perfect-hash `SLOTS` table in
     `compiler/syntax/src/keyword.rt`, and re-proving it.
   - `at_word` is already Rattle's mechanism for contextual words (`at_word (codes "safe")` in
     `specs/Grammar/Items.antt`). Danger's `proc`, `machine`, `shared`, `invariant`, `property`,
     `spec`, `refines`, `monitor`, `receive`, `send` and the rest all use it.
   - Each production is added to the AnTT grammar, `compiler/syntax/specs/Grammar/*.antt`, and to
     the parser, and the existing proof that the parser matches the grammar is extended to cover it.
3. **One MIR, two meanings.**
   - The explorer consumes the MIR that `compiler/lower` produces for the native build, so what
     is checked is what runs.
   - Rattle already gives MIR a formal semantics with threads, choice and fairness
     (`logic/semantics/machine/src/{Machine,Fairness}.antt`). Danger's model meaning is that
     semantics restricted to Danger's interleaving points, which is the reduction theorem in
     DESIGN.md section 2.
4. **Checking stays off the build path.**
   - `rattle build` never runs the explorer.
   - `rattle check` and `rattle test` are separate driver commands, and their work is queries,
     so an unchanged item is not re-lowered.

## What Rust has that the fork gives up

Rattle's [GUIDE](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md#what-is-missing)
lists what it lacks. Each gap that matters to Danger, and what the fork does about it:

| Rust has | Rattle | Danger on the fork |
|---|---|---|
| Speed from LLVM's optimizer | Its own O3 code generator; generics may run through witness tables unless specialized | Unmeasured. F2's gate compares against rustc, and a miss sends the native build to the LLVM fallback in [roadmap.md](roadmap.md) for release builds. |
| Many targets (AArch64, macOS, Windows, embedded) | x86-64 Linux only | Inherited. ARM is where weak memory orderings cost the most, so adding it is also when `Relaxed` and acquire/release become worth modeling. |
| `Relaxed` atomics | Strengthened to acquire/release | Five orderings in the grammar, modeled by the checker and emitted exactly by LLVM ([syntax-v3.md](syntax-v3.md)). |
| Unwinding, `catch_unwind`, destructors on panic | Panics abort | Matches Danger's model, where a panic is an assertion failure and ends the run. |
| Run-time overflow and bounds checks | Proof obligations in plain Rattle; run-time checks in the Rust dialect | Process bodies are written in the Rust dialect until Danger's steps carry contracts. |
| Compile-time errors for types that are too large or recursive | Some abort at run time in generic code | Inherited. The checker reports such an abort as an assertion failure, but only within the model's bounds. |
| crates.io, Cargo, build scripts, procedural macros | None | Inherited. A Danger program can use only Rattle's standard library and what is vendored as source. |
| `static mut`, `union`, `repr(packed)`, `asm!`, `include_bytes!` | Missing | Inherited. Danger's `shared` state never needed `static mut`. |
| Line tables and unwind tables for debuggers and profilers | Function names only | Inherited, so a native-side failure has no source line. The model side is unaffected: its traces name source lines. |
| Maintenance, tooling, community | A research preview, unmaintained | The fork carries Rattle alone. Keeping the back ends byte-identical keeps upstream fixes mergeable if any arrive. |

The prototype, which emits Rust, has every row's Rust column. The fork trades those for Rattle's
compile speed, its proofs and its more permissive borrow checker.

## Open decisions

These need answers before F1, because they shape the grammar.

**Ghost has two meanings.**
- **The conflict:**
  - Rattle's `ghost` is proof-only AnTT text, which the resolver drops before MIR exists
    (`resolve/src/headers.rt`, `Written::Ghost`).
  - Danger's ghost is executable state that only the model runs.
- **Recommendation:**
  - Keep Rattle's `ghost` meaning unchanged.
  - Spell Danger's executable form `ghost var NAME: T = e;` at item level, and
    `ghost { .. }` inside a `proc`, where Rattle has no ghost statement.
  - Lower both to MIR inside a region marked model-only, which the native lowering omits.
  - This is the one place the fork touches `compiler/lower`.

**Memory orderings are in the grammar.** [syntax-v3.md](syntax-v3.md#atomics-and-memory-orderings)
gives Danger five orderings, with `seqcst` as the default. The checker models them: it first tests
whether the program is robust, and explores Rattle's view semantics otherwise. The dev back end
runs `relaxed` as acquire/release, which only narrows behavior. LLVM emits each ordering exactly.

## Milestones

### F0: a build host, and upstream green

- **Work:** bootstrap the fork unchanged on the build host and keep `build/rattle`.
- **CI:**
  - Run the upstream tests on the fork's CI.
  - Add a job that diffs `compiler/backend` against upstream and fails on any difference.
- **Gate:** stages 4 and 5 match byte for byte, and the upstream tests pass.

### F1: the grammar

- **Productions:**
  - Items: `shared`, `ghost var`, `proc`, `machine`, `invariant`, `transition`, `property`,
    `spec`, `refines`, `monitor`, `model`, `expect`.
  - Statements: `load`, `store`, the RMWs, `lock .. until`, `receive`, `send`, `choose`,
    `announce`, `label`, `goto`.
- **Files touched per production:**
  - Grammar: `specs/Ast.antt`, `specs/Grammar/{Items,Expressions}.antt`.
  - Parser: `src/parser/{items,blocks}.rt` and `src/form.rt`.
  - Parser specs: `specs/Internal/Productions/*`, `specs/Internal/Meaning.antt`.
  - Lemmas: `lemmas/Grammar/{Items,Depth/Items}.antt`.
  - Views: `src/view/*.rt`, `specs/Views.antt`.
  - Resolver: `resolve/src/headers.rt` (`Written`).
  - Formatter: `tools/format`.
- **Status:** the proved parser takes all of v3's concrete syntax. `resolve` refuses each item
  (`shared` with `level`, `aux`, `param`, `variant`, `invariant`, `transition`, `proc`,
  `property`, `fair`, `refines`, `model`, `expect`, `machine`, `spec`, `monitor`) with its own
  `Unsupported` feature, and `typeck` refuses each statement (the atomics, `send to`, `goto`,
  `label`, `start`, `aux`, `lock`, `choose`, `receive`). Their productions live in
  `specs/Contextual.antt` (the word tests), `src/parser/danger.rt` and the files above. Where the
  parser departs from v3 is in
  [syntax-v3.md](syntax-v3.md#changes-made-for-the-proved-parser).
- **Gate:**
  - The parser proofs check.
  - Every example in `examples/` of the prototype repo parses.
  - Every Rattle source in the repo still parses to the same tree.

### F2: the native meaning

- **The library:** `library/std/src/danger/` holds:
  - mailboxes: a queue per process with sender tags and selective, timed receive;
  - process sets as scoped threads;
  - the condition-variable `lock .. until`;
  - `choose`.
- **Desugaring:** in `compiler/elaborate`, each Danger construct turns into calls to that library
  and to `core::sync::atomic`, with Rattle's own `Mutex` underneath. A `machine` desugars to a
  `proc` exactly as the prototype does.
- **Borrow checking:** the native build is borrow-checked by Rattle's Polonius checker, not by
  rustc.
- **Gate:**
  - `rattle run` on every example gives the native output the prototype gives.
  - The MPMC queue benchmark, built at O3, is within 10% of the hand-written Rust in
    `bench/mpmc_handwritten.rs` built by rustc with `-O`. Rattle has its own optimizer, not
    LLVM's, so this gate measures the requirement that Danger run as fast as Rust; matching
    hand-written Rattle would not.
- **The prototype's route to the same back ends:** `danger build --backend rattle|rattle-o3|llvm`
  compiles the prototype's emitted native Rust with the fork, and `scripts/backends.sh` compares
  every example with the rustc build. That measures the gate's back ends before the desugaring
  exists, but Rattle then checks the emitted Rust, not Danger's syntax.

### F3: the explorer

**Build it from `compiler/interpreter`,** which already steps threads over MIR one statement at a
time, with atomics, futexes and deadlock detection. It needs four changes:
1. **Enumerated choices.** `Choices` (`src/choices.rt`) becomes an oracle that replays a recorded
   choice vector and enumerates the next choice. A state is kept as its fingerprint, its parent
   and its step's picks, and is rebuilt by replay from the nearest ancestor in a small cache of
   snapshots; counterexamples are replayed from the start. Snapshots share unwritten blocks and
   one table of types, so a state's memory is its node, not a machine.
2. **Canonical state hashing.**
   - Addresses and function pointers are deliberately random, so states must be canonicalized
     before hashing. Each block is named when it is made, by what it is (a static, a thread's
     copy of a thread local) or by the lowest free slot of the thread that made it, and a pointer
     hashes as its block's name and offset.
   - Memory hashes as a sum of per-block hashes, each cached while its block is unwritten, so a
     step rehashes only what it wrote.
3. **Coarse interleaving.**
   - A step runs one thread to its next visible operation: an atomic access, a fence, a futex
     wait or wake, or a spawn, `N* V`. Native MIR has no proven left movers (a futex wake and a
     release store are not), so the prototype's `(R | N) L*` folding doesn't carry over.
   - `--fine` also splits at every plain access, and the two modes must agree.
   - `--opaque CRATE,...` takes a crate's operations, such as the allocator's, as part of the
     step around them; without it the runtime's own atomics multiply the states.
4. **Predicates as MIR functions.**
   - Invariants, transitions, property bodies, refinement maps, spec actions and monitors compile
     to ordinary Rattle functions over a generated view of the state.
   - The explorer calls them through the interpreter, so a predicate is compiled by the same
     compiler as the code it judges.

Fairness, liveness lassos, refinement checking and the `--spec` explorer move over from
`danger-rt/src/check.rs`, rewritten in Rattle.

**Where it stands:** [explorer.md](explorer.md) has what `rattle interpret --explore` does, its
proof obligations, its runs on native programs and the prototype's examples, and its speed.

**Gate:**
- `rattle test` on every ported example reproduces every verdict in its `expect` lines, in both
  atomicity modes.
- On the slow Paxos pass, the state count is within 10% of the prototype's.

### F4: queries

- **The query:** `DangerModel(ItemId)` reads `Key::Mir` and produces the explorer's step table.
- **Where it lives:** in `driver/src/query.rt`, with its specs in
  `driver/specs/{Keys,Ranks,Inputs,SameKeys}.antt`.
- **Effect:** editing a predicate rebuilds only the predicate, and editing one process rebuilds
  only its step table.

### F5: proofs

**What the existing proofs already cover:**
- Rattle proves the parser, the engine and the safety of the interpreter.
- It does not prove that the interpreter agrees with `logic/semantics`, so the explorer starts
  where the interpreter is: safe, but its agreement with the semantics is tested, not proved.

**What to prove, in order:**
1. The reduction theorem over `logic/semantics/machine`: coarse steps preserve the reachable
   states visible at interleaving points.
2. Fairness transfer, against `machine/src/Fairness.antt`.
3. The explorer's step function agrees with `Denotation.antt` on Danger's subset.

## What stays in the prototype repo

[JackDanger/danger](https://github.com/JackDanger/danger) stays the reference:
- **Examples:** it keeps the examples and their `expect` lines, which are the fork's acceptance
  tests.
- **Design:** it keeps the design documents.
- **The prototype compiler:** it stays the oracle that F2 and F3 are compared against. It is
  retired when the fork passes both gates.
