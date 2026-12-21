# Is Danger more powerful than Rust and Rattle?

This page states what "more powerful" means for Danger, and gives for each part of it either a
machine-checked proof, a check anyone can rerun, or a plain statement that it does not hold yet.
A reader should be able to tell which is which from every line.

## What the claim means

Danger is more powerful than a language L when four things hold:

1. **Conservative.** Every L program is a Danger program, with the same meaning.
2. **No guarantee lost.** Every property L checks at compile time, Danger checks too.
3. **Strictly more.** Danger states and checks properties of concurrent programs that L cannot,
   and so refuses programs L accepts that are wrong by their own stated properties.
4. **No speed lost.** A Danger release binary runs as fast as the same program built by L.

## Against Rattle

| Part | Holds? | Evidence |
|---|---|---|
| Conservative | Yes for the library crates tested, in the default build mode | The fork adds only contextual words, each behind a parser test, and Rattle's parser theorem (parser equals grammar) is rechecked with every addition. That theorem does not say the new grammar accepts old programs unchanged, so `scripts/conservative.sh` checks it on a corpus: `core`, `os`, `access`, `heap`, `global`, `alloc` and `std`, compiled by upstream Rattle and by the fork, give byte-identical MIR after the compiler-version line. It does not yet cover `arena`, `bump`, the compiler's own crates, or `--no-debug-assertions`, where the fork deliberately differs: Rust-dialect `+ - *` wrap there, as `rustc -O`'s do, where upstream aborts. |
| No guarantee lost | Yes, for what is shared | The back ends are byte-identical to upstream (the diff of `compiler/backend` is empty). The fork changes the front end (syntax, resolve, typeck, elaborate, MIR) only to add Danger's items, which resolve refuses until they are lowered, and for the release-wrap setting above, whose contracts are not yet rechecked ([llvm-backend.md](llvm-backend.md)). |
| Strictly more | Yes | See "The separation". Rattle has threads, atomics and `#[total]`, which assumes fairness to prove termination, but no processes, mailboxes, temporal properties, refinement or model checking, and it runs `Relaxed` as acquire/release. |
| No speed lost | Yes | The Rattle back ends are Rattle's own. The LLVM back end is a second route, faster than Rattle O3 on four of the seven benchmarks in [llvm-backend.md](llvm-backend.md) and level on the contended queue; on `word_frequency` and `generic_dispatch` Rattle O3 is faster, and a build can pick either. |

## Against Rust

| Part | Holds? | Evidence |
|---|---|---|
| Conservative | **No.** Only for the Rust dialect Rattle reads | Programs that need unwinding, `union`, `repr(packed)`, `repr(C)` on enums, `asm!`, `core::arch`, procedural macros or build scripts do not compile. Each is a row in the ledger in [syntax-v3.md](syntax-v3.md); unwinding is designed in [unwinding.md](unwinding.md). A Cargo package's procedural macros and build scripts are written, unbuilt, for `danger build` of a `Cargo.toml`. Their trust and their gaps are in "What a Cargo build trusts" below. Macro hygiene is kept by renaming, and refused where it can't be kept. |
| No guarantee lost | **Yes for release builds on x86-64**, which carry a verdict, with Rattle's own back ends or LLVM. Not for rustc, AArch64 or `--unproved` builds | Ownership, borrowing, lifetimes, `Send` and `Sync` are checked, and Rattle's borrow checker accepts conditional-return borrows rustc's NLL refuses (Rattle's GUIDE, "Borrow checking"). An unproved Rattle build has known type-checker holes through which safe code can make a borrow `'static`, pass any type as `Copy` or `Send`, or index without a bounds check (Rattle's `docs/THREAT_MODEL_DETAILS.md`, "Safe code can corrupt memory in an unproved build"). A verdict rules those out. `danger build --release` with `rattle`, `rattle-o3` or `llvm` proves the emitted program, runtime included, safe with the trusted compiler against a standard library that Bazel proved without debug assertions, or fails. Rattle's back ends ship the executable the verdict compiles; LLVM compiles the whole-program MIR the verdict wrote, checked by its SHA-256, and fails rather than stub a function it can't compile. All six examples and all 14 variants get verdicts, in 3 to 9 s each, and so do `bench/word_frequency.rs`, `bench/generic_dispatch.rs`, `bench/alias_kernel.rs` and `bench/mpmc_handwritten.rs`; a read out of bounds through a raw pointer gets none. Proving costs the release binary nothing measured: on `mpmc_queue`, Rattle O3 ran in 501.2 ms with a verdict against 535.8 ms for `rustc -O`, and LLVM ran `alias_kernel` in 308.8 ms with a verdict against 309.6 ms without, and `mpmc_handwritten` in 536.0 against 533.6 ms. An LLVM verdict trusts more than a Rattle one: mir-llvm's lowering, `runtime.c`, compiler-rt, clang-19 and lld, and the `noalias`, `readonly` and `dereferenceable` facts it takes from `.references` files that the trusted compiler writes but no proof checks, which also assume the program and library obey Tree Borrows, which MIR's semantics doesn't state ([proof-track.md](proof-track.md) plans the proofs that remove these assumptions). Not covered either way: AnTT's own trust base, which the threat model lists. The library's arithmetic wraps on overflow in a release build as rustc's does (`scripts/release-wrap.sh`). A verdict says only that the program is safe: it may still panic or loop. rustc has open soundness holes of its own and no verdict to close them. |
| Strictly more | Yes | See "The separation". Rust can state none of these properties in the language. Its ecosystem has loom and Miri, which explore or check executions of test harnesses. Danger checks the program's own stated invariants, temporal properties and refinements over sequentially consistent executions, and refuses a program whose weak orderings could make that unsound. |
| No speed lost | Mostly, through the LLVM release build | Release builds wrap on overflow as `rustc -O`'s do, and the LLVM path emits Rust's `noalias` (the price: `unsafe` code must obey Tree Borrows). On a quiet host, the LLVM release build is as fast as `rustc -O` or faster on six of seven benchmarks: 307 against 412 ms on `alias_kernel`, 129 against 160 on `word_frequency`, 375 against 400 on `collatz`, and level on `sieve_matmul` and the contended queue. It is behind on `generic_dispatch`, 403 against 324 ms, until a lemma about `split_first_mut` lets it emit `inbounds` on the slice iterator's step. The numbers and causes are in [llvm-backend.md](llvm-backend.md). On AArch64, Rust's `Relaxed` costs an acquire load (`ldar` or `ldapr`) and a release store (`stlr`) where rustc emits a plain `ldr` and `str`, and acquire-release read-modify-writes, until Rattle's machine gains a relaxed mode. A bare `ldr` is unsound against the machine, which forbids load buffering (`Relaxed.antt`), and so is a bare `str`, which lets a reader see stale data after a flag (`Views.antt`); herd7 checks both. x86-64 pays nothing. The cost has not been measured on hardware ([llvm-backend.md](llvm-backend.md)). |

## What a Cargo build trusts

`danger build` of a `Cargo.toml` runs code from crates.io before the fork sees any source
([rust-reach.md](rust-reach.md), "Cargo, build scripts and procedural macros"):
- **The build machine trusts every build script and procedural macro,** exactly as `cargo build`
  does. They run here, unsandboxed, with the user's privileges.
- **The program's checks trust neither.** A macro's output is source text, and a build script's
  cfgs, environment and files are inputs. The fork checks the code that results as it checks any
  code, so they can't weaken a guarantee the fork gives that code. A Cargo build carries no verdict
  yet, so that guarantee is an unproved build's.
- **Fidelity to rustc is trusted, not proved.** That covers the rewriter that decides which calls
  are procedural macros, configures a derive's input and splices the output, and the expander that
  carries token streams as text. `mixed_site` hygiene is kept by giving definition-site locals
  fresh names. A wrong renaming fails to resolve, which is loud. Labels that collide, and format
  strings that capture a renamed local, are refused ([rust-reach.md](rust-reach.md), "Hygiene").
  `def_site` is not available to the host's macros.

## The separation

Every program below is compiled without complaint by `rustc -O`, by Rattle's compiler (as an
unproved build, since none of them carries Rattle contracts) and by the LLVM back end, and every
one breaks the property its file states. `danger check` finds each break and prints the trace
that reaches it. `scripts/separation.sh` reruns the whole table.

| Program | Bug variant | `danger check` finds |
|---|---|---|
| alternating_bit | `ignore_bit` | an out-of-order delivery, 3 steps |
| alternating_bit | `any_ack` | an item acknowledged before delivery |
| epoch_reclamation | `lag_one`, `load_before_pin`, `skip_stale` | a reader using freed memory |
| mpmc_queue | (the published queue) | a consumer reading a slot before it is written |
| mpmc_queue | `crossbeam_fix, publish_first` | the same, with the fix undone by reordering |
| paxos | `propose_own`, `first_promise` | two different values chosen |
| peterson | `bug` | two processes in the critical section |
| termination | `no_blacken`, `no_counters` | termination announced while work remains |
| termination | `never_whiten` | a fair run that never detects termination |
| termination | `unsigned_counter` | an overflow that a release build would wrap silently |

## The proofs behind the checker

A "pass" from `danger check` is only as good as its checker. These are the facts it rests on,
checked by AnTT in CI. [proofs/README.md](../proofs/README.md) states each one precisely.

- **Reduction** (`Reduction.antt`, `Finishing.antt`): every fine run that reaches a state is
  matched by an interleaving of whole `(R|N) L*` steps that reaches the same state, once a coarse
  trace that stops partway through a step is finished.
- **What a property sees** (`Stuttering.antt`): with left movers invisible to properties, a fine
  run and its coarse reordering differ only by repeated states, so finite leads-to and
  refinement checks agree, and so do `model` constraints and a lasso's leads-to verdict
  (`Lassos.antt`).
- **Commutation** (`Mailboxes.antt`, `Locks.antt`, `World.antt`): sends and unlocks are left
  movers over the product of channels and locks.
- **Memory orderings** (`AcquireOrder.antt`, `LoadBuffering.antt`): from the ARMv8 model's
  stated facts, acquire loads make program order plus reads-from acyclic, so there is no load
  buffering. Store buffering is not ruled out by this; the checker refuses programs whose weak
  orderings race. A stronger ordering only removes executions.
- **Races** (`Races.antt`, `Rc11.antt`): the prototype's partial happens-before tracking reports
  every race the full relation has, and its edges are RC11 happens-before edges.

## What is not proved

These are trusted, and each is named here so nobody mistakes it for proved:

- That both checkers split a coarse step at a lock acquire when they judge liveness. Without the
  split, a process that takes and releases a lock in one step starves another in a weakly fair
  fine run whose coarse image is unfair (`Lassos.antt`, `weak_fairness_does_not_carry_over`), so
  coarse mode could pass a liveness property that `--fine` fails. With it, the coarse image shows
  the lock held somewhere whenever the fine loop holds it, so weak fairness for an acquire
  carries over (`Completion.antt`, `the_split_shows_a_held_lock`,
  `fairness_carries_over_with_the_split`). That proof assumes the holder is treated fairly, so
  its unlock, which is always enabled, fires. The rest is proved over coarse steps:
  - Finite runs (`Stuttering.antt`). If no left mover changes what a property sees, a fine run
    and its coarse reordering show the same states once repeats are merged. So finite leads-to
    and refinement checks agree, and so do the pending left movers that weak fairness makes a
    step finish. A property that sees a left mover's effect can disagree
    (`a_seen_mover_changes_the_view`).
  - Lassos, the shape the explorer finds (`Lassos.antt`). A lasso's leads-to verdict depends only
    on its views up to repeats (`the_lasso_verdict_ignores_stutter`). Mapping each fine state to
    the state its pending left movers reach keeps every view
    (`the_coarse_image_keeps_the_verdict`).
  - Weak fairness carries over from a fine lasso to that image in two cases. One is when no
    other process's pending left mover enables a process's step
    (`fairness_carries_over_without_help`). The other is when what a left mover enables stays
    enabled until the process moves, as a receive does, given that the fine loop enables it
    somewhere (`fairness_carries_over_when_enabling_persists`).
  - `model` constraints prune both modes alike under the same condition (`constraints_agree`).
    The compiler evaluates them in the invariants' view, which cannot name a mailbox or a lock's
    owner, and DESIGN and syntax-v3 say a constraint may not. One that read a mailbox length
    would break this (`a_constraint_that_sees_a_mover_prunes_one_mode`).
  - Lipton's lemma on states (`Completion.antt`), which that map rests on. A fine state is a
    world and its pending left movers, and finishing runs them. A left mover's step leaves the
    finished state unchanged (`a_mover_step_is_a_repeat`). A step that starts a process's next
    step is that coarse step from the finished state (`a_step_is_a_coarse_step`). Finishing
    keeps the view (`finishing_looks_the_same`). The model fixes a step's left movers when the
    step starts.
  - Today no property can name a mailbox or a lock's owner, and the checker must keep it so.
    `danger test` runs every expectation in both atomicity modes as a cross-check.
- That sends always complete. The prototype's native network panics past 32 queued messages,
  where the proofs assume a send never blocks.
- That the prototype's step semantics is an instance of RC11, which its DRF-SC refusal relies
  on, and RC11's program-level DRF-SC theorem itself, which is cited. `Rc11.antt` proves that the
  five orderings are RC11's modes, that the checker's happens-before edges are RC11's, and that an
  execution with no race at all is SC. It also checks that one execution is not enough when
  `seqcst` accesses race: the refusal is sound only because it looks at every SC execution.
- The LLVM lowering (about 5,450 lines of Rust), LLVM, lld and the C runtime. `differential.sh`
  tests them against Rattle's back ends and its MIR interpreter; they are not proved.
- Both explorers: the prototype's, and the one being built from Rattle's interpreter
  ([rattle-fork.md](rattle-fork.md), F3).
