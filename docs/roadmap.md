# From prototype to a standalone compiler on LLVM

The goal: a `danger` toolchain whose only outside dependency is LLVM (its libraries, `lld` and
`compiler-rt`). No rustc, no C compiler, no Rattle, at build time or run time.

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

*Gate:* all five examples are rewritten in pure Danger, and `dangerc` type-checks them with no rustc
involved.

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
- `lld` links. Release builds use the standard LLVM pass pipeline. Debug builds use `-O0` with FastISel
  and split each function into its own codegen unit, compiled in parallel.
- The model lowering moves from Rust text to DIR. The model compiles to native code through the
  same back end and links against the explorer.

*Gates:*
- **Native and model agree.** For every example and variant, the native binary and the model agree.
  The model's traces replay on the native binary under a deterministic scheduler.
- **No speed regression.** The MPMC benchmark runs within noise of the hand-written Rust version.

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

- **Parallel BFS.** Use a lock-free fingerprint set, with the frontier sharded across threads.
- **State-space reductions:**
  - symmetry reduction over `proc` index sets;
  - partial-order reduction, using the mover classes DIR already computes.
- **Disk-backed state storage.** Spill the frontier and the fingerprint set to disk, so Paxos-sized
  models stop being limited by RAM.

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

Speed is built into M1–M3 through the choices of witness tables, a data-oriented front end and
per-function codegen units. M7 makes edit-to-binary incremental:

- **Query-based caching.** Cache each query keyed by a hash of its inputs, and recompile only the
  functions whose DIR changed.
- **Object caching and incremental linking.** Keep per-function object files, and relink with
  `lld`'s incremental mode.
- **Run checking off the critical path.** `danger check` and the borrow checker's error reporting
  must never block code generation of unaffected functions.

*Gate:* Publish benchmarks (debug clean build and one-function edit-to-binary) on a fixed corpus,
against rustc and Rattle on equivalent programs.

*Risk:* LLVM at `-O0` may not reach Rattle's target of under 100 ms. If measurement shows LLVM
codegen dominates, the fallback is a small direct-to-machine-code debug back end for x86-64 and
AArch64, as Zig did. It stays within the "no Rust, no C" constraint, but it is a second back end to
maintain, so build it only if the M7 numbers call for it.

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
Rust's. M4 and M5 can proceed in parallel once M3 emits code. Self-hosting (M6) comes after those,
not before. Writing the compiler in Danger before Danger has a mature borrow checker and standard
library would mean debugging the language and the compiler at once.
