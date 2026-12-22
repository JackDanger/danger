# From prototype to a standalone compiler on LLVM

Danger is being built as a fork of Rattle ([rattle-fork.md](rattle-fork.md)). This page is the
fallback, to follow if the fork cannot be built or maintained.

The goal: a `danger` toolchain whose only outside dependency is LLVM (its libraries, `lld` and
`compiler-rt`). No rustc, no C compiler, no Rattle, at build time or run time. Code written in
Danger itself, such as a debug back end or a linker, does not count against that.

## Where Rattle's compile speed comes from

Rattle's README states its speed as a goal (debug builds 10x faster than rustc, under 100 ms from
edit to binary in incremental mode) and publishes no benchmark. Its source shows how it means to get
there:

1. **No LLVM.** Rattle has its own x86-64 back end with three code generators:
   - `baseline`, one pass per function;
   - `quick`, for dev builds, with linear-scan register allocation;
   - `optimizing`, for O3.

   It also has its own assembler, object format and linker. All three generators share one ABI, so
   their objects mix: the standard library is prebuilt at O3 and linked into dev builds.
2. **Generic code is compiled once.** Generics use Swift-style witness tables, and monomorphization
   is only an optimization. Dev builds specialize, inline and fold in a single walk, under a
   per-function fuel budget, so generic code is not left slow.
3. **Exports that change rarely.** A crate's export file holds only its generic and inline bodies.
   Editing any other body leaves the file unchanged, so downstream crates are not rebuilt.
4. **A query engine with early cutoff.** It uses the red-green algorithm of rustc and Salsa and
   Skyframe-style restarts. Correctness is defined as agreement with a clean build.
5. **The executable is patched in place.** `rattle build --unproved --incremental` and `--watch`
   redo only what an edit reaches and patch the existing binary, with no relink.
6. **A data-oriented front end.** Flat tables with typed indices, a syntax tree in one array, and
   keywords found by perfect hash. A first pass reads only each item's outline, skipping bodies.
7. **A parallel work pool.** It uses guided self-scheduling.
8. **Proofs off the fast path.** `--unproved` skips them, and dev mode rechecks only what changed.
9. **One target.** Rattle supports only x86-64 Linux without glibc, so it needs only one back end.

The lesson for Danger: the dev-build speed comes mostly from items 1 and 5, and LLVM provides
neither. LLVM can make release binaries as fast as Rust's. On its own it cannot make Rattle-class
debug builds: it is slow even at `-O0`, and `lld` does no incremental linking. Danger therefore
needs two back ends, one written in Danger and one on LLVM, as Rattle has two of its own.

## What the prototype borrows from Rust

`dangerc` parses only the layer Danger adds: `shared`, `ghost`, `proc`, mailboxes, atomic blocks,
invariants, fairness and refinement. Everything inside that layer is Rust text that `dangerc` copies
through unparsed: function bodies, expressions, types, `const fn`, `Vec`. The rest also comes from
Rust:

| Concern | Supplied today by |
|---|---|
| Expressions, types, traits, generics, closures, patterns | rustc, on the copied-through text |
| Borrow checking, `Send`/`Sync`, drop order | rustc, run on both generated programs |
| Code generation, optimization, linking | rustc and LLVM |
| Threads, atomics, condvars, allocation, formatting, panics | Rust `std` |
| The model checker | `danger-rt`, written in Rust |
| The compiler itself | Rust |

Replacing rustc means building a complete language, not a smaller compiler. Most of the work is in
the first three rows.

## The core architectural change: one IR, two meanings

The prototype derives the model at source level: it rewrites each `proc` into a resumable state
machine as Rust text, then asks rustc to check that program as well. The standalone compiler
derives both meanings from one mid-level IR (DIR, in the role of rustc's MIR). DIR is a control-flow
graph over places, built after type checking, and every later stage reads it:

```
source → lex/parse → resolve → type check → DIR → borrow check ┬→ erase ghosts → LLVM IR → native binary
                                                                └→ cut at step boundaries → model → danger check
```

The model then comes from a program the borrow checker has already accepted, so it needs no
second check. Step boundaries, mover classification and Lipton reduction are DIR passes. The
prototype's hoisting of locals into a state struct becomes "spill the locals that are live across
a step boundary", which is what an async/coroutine lowering already computes.

## Milestones

Each milestone has a gate that can be checked. The whole time, `scripts/verify.sh` must produce
the verdicts in `examples/expected.txt`.

### M1: a real Danger language, hosted on Rust (stage 0)

`dangerc` (still written in Rust) parses the full language, with no Rust copied through: items,
expressions, patterns, structs, enums, traits, generics, closures, modules, `unsafe`, and integer
and atomic types. Name resolution and type inference are bidirectional, with trait solving.
Generics in debug builds use Swift-style witness tables, so code is not copied per instantiation,
which is the main compile-speed lever. Release builds monomorphize.

The compiler's skeleton is built for speed from the first commit, because retrofitting it later is
the expensive path (rustc's incremental compilation took years):
- data-oriented tables with typed indices;
- a query engine with red-green early cutoff;
- outline-first parsing;
- export files that carry only generic and inline bodies.

*Gate:*
- All five examples are rewritten in pure Danger, and `dangerc` type-checks them with no rustc
  involved.
- A test confirms that editing a non-generic body leaves the crate's export file unchanged.

### M2: DIR and the borrow checker

- Lowering to DIR.
- A Polonius-style, location-sensitive borrow checker. This is Rattle's choice, and it accepts a
  superset of the programs NLL accepts.
- Two-phase borrows, reborrows, drop check, moves out of places, the `Send`/`Sync` auto traits,
  `unsafe` checking.
- Danger's own static rules, which `sema.rs` checks today:
  - shared state is only touched inside atomic operations or under its lock;
  - ghost-to-real flow is forbidden;
  - a lock may not escape.

*Gate:* Translate rustc's borrow-checker UI test suite into Danger and require the same accept/reject
verdict on each case. That suite is how "the same guarantees as Rust" gets measured instead of
asserted. Each place where Danger is deliberately more permissive (Polonius) is listed with its
reason.

### M3: LLVM code generation and the model from DIR

- DIR becomes LLVM IR through the LLVM C API: SSA construction, layouts, calls, enum layout with
  niches, and atomics mapped to LLVM orderings (`seq_cst` everywhere at first, as in the prototype).
- Debug info comes from DIBuilder.
- `lld` links. Release builds use the standard LLVM pass pipeline.
- Until M3b exists, debug builds also go through LLVM, at `-O0` with FastISel and one codegen unit
  per function, compiled in parallel.
- The model lowering moves from Rust text to DIR. The model compiles to native code through the
  same back end and links against the explorer.

*Gates:*
- **Native and model agree.** For every example and variant, the native binary and the model agree.
  The model's traces replay on the native binary under a deterministic scheduler.
- **No speed regression.** The MPMC benchmark runs within noise of the hand-written Rust version.

### M3b: a dev back end written in Danger

For x86-64 and AArch64, write a back end in Danger for dev builds, following Rattle's design:
- **Two code generators.** A one-pass baseline generator, and a quick generator with linear-scan
  register allocation.
- **Specialization.** Fuel-bounded specialization and inlining in a single walk over DIR.
- **Machine code and binaries.** An assembler, an ELF and Mach-O writer, and an executable laid out
  with slack so that an edit can patch it in place.

**Shared ABI.** It must match the LLVM back end's ABI exactly. Objects from both then link
together, and the standard library ships prebuilt by LLVM at O3, so dev builds still run fast
library code. Other targets keep LLVM `-O0` for dev builds: slow builds, but working.

*Gates:*
- **Same behavior.** Every example and variant behaves the same under both back ends, and so does
  a differential fuzzer over DIR.
- **Mixed builds.** Mixed builds (dev code with the O3 standard library) pass `verify.sh`.

### M4: a runtime and standard library in Danger

- **Platform layer:**
  - Linux: raw syscalls for `clone`, `futex`, `mmap` and I/O, so no libc.
  - macOS and Windows: the OS's own system library (`libSystem`, `kernel32`). That is the platform
    ABI, not a C toolchain dependency.
- **Core and runtime:**
  - `core`: integers, slices, `Option`/`Result`, iterators, formatting, atomics.
  - `alloc`: an allocator, `Vec`, `String`, `Box`, `HashMap`.
  - The thread and mailbox runtime that `danger-rt/native.rs` provides today.
- **Panics:** abort by default. Unwinding comes later, using LLVM's `libunwind`.
- **Intrinsics:** `memcpy`, 128-bit arithmetic and the rest come from LLVM's `compiler-rt` builtins.

*Gate:* A Danger program links into a static Linux binary, and `ldd` reports nothing but the
binary itself.

### M5: the model checker in Danger

Rewrite the explorer in Danger and add what the prototype lacks:

- **Parallel BFS.** Shard the frontier and compare complete state keys across workers.
- **State-space reductions:**
  - symmetry reduction over `proc` index sets;
  - partial-order reduction, using the mover classes DIR already computes.
- **Disk-backed state storage.** The [local checker](explorer.md#local-state-storage)
  already pages discovery records and liveness edges to disk. Extend paging to
  the MIR component table and cycle-search stack.

The checker's parallel exploration is itself concurrent code with shared state. Model its core in
Danger and check it with the previous checker before trusting it.

*Gate:*
- **Same verdicts.** The new checker gives the same verdicts and state counts as `danger-rt` on
  every variant.
- **Bigger Paxos.** Paxos with symmetry reduction covers larger configurations than today's
  3 acceptors and 2 proposers.

### M6: self-hosting

- Rewrite `dangerc` in Danger, one module at a time:
  1. lexer
  2. parser
  3. resolver
  4. type checker
  5. borrow checker
  6. code generation
- Bootstrap in stages:
  1. The Rust-hosted stage-0 compiler builds stage 1.
  2. Stage 1 builds stage 2.
  3. Stage 2 builds stage 3.
  4. Stages 2 and 3 must be bit-identical.
- Then remove the Rust compiler from the repository.
- Bootstrapping from scratch must not bring Rust back. Each release therefore publishes the
  compiler as LLVM bitcode. `llc` plus `lld` turns that file into a working stage 0 on any LLVM
  target. This is how the toolchain keeps "LLVM only" true from a clean machine.

*Gate:* A clean container that has only LLVM installed builds the compiler from the bitcode seed,
then builds itself to a fixed point, then passes `verify.sh`.

### M7: compile speed comparable to Rattle

The skeleton (M1), witness tables (M1) and the dev back end (M3b) supply most of the speed. M7
closes the edit-to-binary loop:

- `danger build --watch` recompiles only the functions whose DIR changed, then patches the running
  binary in place, with no relink.
- `danger check` never blocks code generation of unaffected functions, nor does the borrow checker's
  error reporting.

*Gate:* Publish benchmarks (debug clean build and one-function edit-to-binary) on a fixed corpus,
against rustc and Rattle on equivalent programs.

*Risk:* The Polonius-style borrow checker. Location-sensitive analysis has been slow in rustc's
implementations. Run a location-insensitive pass first, and fall back to the full analysis only for
functions that pass fails on, the strategy of rustc's Polonius alpha. M2 must also measure borrow
checking time per function, not only correctness.

### M8: tooling

- A package manager and build tool. `danger build`, `check`, `run` and `test` already exist as
  commands; they would now run on a lockfile.
- A language server built on the query cache.
- A formatter.
- A debugger story (DWARF from M3, plus `lldb`).
- **Model counterexamples as debugger replays.** A violation found by `danger check` becomes a
  deterministic replay of the native binary that can be stepped in `lldb`.

## Order and the critical path

The critical path runs M1 → M2 → M3: a full type system, DIR and a borrow checker faithful to
Rust's. M3b, M4 and M5 can proceed in parallel once M3 emits code. Self-hosting (M6) comes after those,
not before. Writing the compiler in Danger before Danger has a mature borrow checker and standard
library would mean debugging the language and the compiler at once.
