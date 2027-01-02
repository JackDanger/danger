# Feature requests

Where Danger works but could be better. Read this before you start on a feature, and add to it
when you finish one.

## Invariants

Every change keeps these or moves toward them. A request that breaks one is
turned down, however useful it is.

1. **Danger is very fast to use.** Nobody, person or agent, waits on it without a reason.
2. **The fast build takes under 100 ms** from an edit to a program that runs.
3. **The release build is of release quality and hyper-optimized**, and is itself reasonably fast
   to make. Its programs are never slower than what `rustc -O` makes of the same source.
4. **Danger is a strict superset of Rust and of Rattle.** Every program that either accepts, Danger
   accepts, with the same meaning.
5. **Danger works on every architecture, eventually.** Nothing new may assume x86-64 without a way
   for another target to supply its own.

Where one does not hold yet, the gap is a request below.

## How to use this file

- **Before a feature:** read the requests in its area. Take one on if it fits the work.
- **After a feature:** ask what would make it more powerful, faster or easier to use. If you will
  not do that now, add it here in the same push. "Done" and "could not be better" are different.
- **An entry** goes under its area as `- **What to have.** What happens today, with evidence: a
  command, file or measurement. What done looks like.` Keep it under six lines. Say `not measured`
  or `not reproduced` where that is so.
- **Search first.** Extend an entry that covers yours.
- **When it ships, delete the entry** in the same commit. Git keeps the history.
- **A wrong result is a bug, not a request.** Fix a false proof, a miscompiled program or a missed
  failure now, or open an issue.

## Requests

### Fast build

- **Benchmark single-module `-flto` double-O3 compile time vs runtime speed.** `rattle/rattle/tools/mir-llvm/compile.sh`
  passes `-flto` to clang on single-module builds even when runtime objects are not bitcode (`not measured` here
  because clang-19 is absent). Done when measured on a clang-19 host and kept only if it beats `-fno-lto` at runtime.
- **Resolve only what an edit of a header reaches.** `danger fast` resolves the whole crate again when an
  edit changes a trait's methods where an impl in another file is derived, is for a type with no size, or
  has an associated type in its header. In a package of 93,000 lines that takes about 105 to 170 ms on a
  busy machine, against 15 to 50 ms for other edits. So does one that adds or takes out a `macro_rules!`, a
  `mod name { .. }` or a `thread_local!`, or that changes the type behind a returned `impl Trait`: 170 to
  290 ms in a package of 600 modules. Done when `tests/edit_speed.rs` holds such edits to 50 ms.

### Superset of Rust and Rattle

- **Build tokio 1.55.** `Pin::as_deref_mut` is now implemented across `core` and `alloc` (`89359d92b`),
  unblocking tokio 1.55.1; `scripts/test-hosted-panics.py` still pins 1.52.3. Done when that script is
  bumped and passes with the newest tokio.
- **Unwinding on every backend (blocked: needs a maintainer decision to change it).** The decision is that
  only LLVM unwinds, and only for a program that asks (`docs/unwinding.md`). The other backends refuse such
  a program, name the setting that asked, and say to use `--backend llvm`. If the decision changes, the
  Rattle backends need landing pads and unwind tables, and their proofs a rule for a caught panic. Done when
  `tools/mir-llvm/tests/programs/unwind_*.rs` run alike with each.
- **A panic of the library's core carries Rust's type of payload.** `unwrap()` on `None`, an index out of range
  and an overflow unwind with a `String` (`panic_from_core` in `std/src/rt.rt`). Rust gives a `&'static str`
  when the text is fixed, and its text for an index or a range names the numbers. Done when
  `unwind_payloads.rs` covers each, and prints what rustc's build does.
- **Unwind out of every library callback.** With `panic = "unwind"`, a panic of a program's closure or impl aborts
  the LLVM build where the library's `unsafe` code calls it: `sort_by`
  (`tools/mir-llvm/tests/programs/unwind_std_sort_by.rs`), `Vec::clone`, `dedup_by_key`, `array::from_fn`, the
  `Ord` of a key in a `BTreeMap` or `BinaryHeap`, the initializer of a `thread_local!`, the body of `thread::scope`
  and a `Drop` that panics inside a `Vec`, `Box` or `Arc`. Rust catches each. `LocalKey::with` shows a way that
  needs no proof (`docs/unwinding.md`). Done when each is a case of `scripts/test-hosted-panics.py`.

### Every architecture

- **Replay optimization proofs per MIR operation.** Format 2 `.pfacts` now bind
  every optimization fact to the canonical `mir_sha256` digest of each MIR function
  (refusing unbound format-1 external files and stale digests in `mir-llvm`).
  Remaining work: independently replay each derivation at individual MIR operation
  granularity inside the emitter so per-operation atomic weakening can be justified
  without function-level digests.

- **Prove overflow methods at the Rust contract boundary.** Translation validation checks
  the low word and flag of signed and unsigned add, subtract and multiply from Rattle
  MIR, and the contract checker now proves and refutes `overflowing_{add,sub,mul}`,
  `checked_{add,sub,mul}` and `saturating_mul` across signed and unsigned widths
  (including exact 64-bit signed multiply and `MIN`/`MAX` constants) and emits
  `no_overflow`/`unreachable_trap` proof facts. Remaining: end-to-end
  `danger build --verify-codegen` execution on a host with `clang-19` and `mir-llvm`.

- **Recheck finished translation proofs on more hosts.** `tv/check_core.py`
  now checks every receipt instance with both AnTT kernels on Linux. A Mac
  can replay its translation and pin the bundle for that check. Done when
  the proved kernel also runs locally on Apple silicon and the two hosts
  agree on every statement hash and reject the same changed proofs.

- **Bound translation validation memory across concurrent builds.** Three workers
  per checker reduced replay time for 15 SQLite functions on Apple silicon from
  13.61 s to 9.57 s. Peak process memory rose from 545 to 672 MiB. Done when
  simultaneous builds can share a memory budget while retaining every solver
  check, AnTT proof and receipt.

- **Select byte reductions per loop.** The verified x86-64-v3 driver cuts the AMD sieve median
  from 91.30 to 87.05 ms in [96 triples](bench/verified-2026-12-29/packed-epyc.csv). A 16-byte
  tail or a separate word reduction makes it repeat the normal pre-link compile. Done when
  both loops get their preferred code in one pass without slowing unrelated kernels.
- **Tune vector loop unrolling across LLVM releases.** LLVM 19's pre-link threshold of 400
  changes only `sieve_matmul` among seven verified x86-64-v3 binaries. A threshold of 1024
  at compile and link time slowed `alias_kernel` from 239 to 798 ms. Done when the same gate
  runs on other supported LLVM versions and targets before any wider rollout.

- **Prove the LLVM projection and argument attributes.** The verdict driver passes optional inline and
  feature sidecars to mir-llvm. `proofs/src/PointerAttributes.antt` and format-2 `mir_sha256`-bound
  `.pfacts` (`inbounds_proj`, `param_noalias`, `sret_noalias`) now let `mir-llvm` attach `inbounds`
  to verified projections and `noalias` to proved-disjoint indirect/pointer/sret parameters while
  preserving defined behavior on unproved before-allocation projections (`docs/proof-track.md`).
  Remaining: automatically emit `inbounds_proj`/`param_noalias` from the whole-program verdict
  driver and verify all seven release benchmarks meet `rustc -O` with and without a proof kit.

- **Bound every recursion of the compiler.** Some passes of the front end recurse once for each level that
  the source nests, so a deep enough source ends the compiler for lack of stack. They are the last lines of
  `compiler/cli/tests/recursion/arm64.txt`, and `library.txt` lacks them. Done when each is a loop or has a
  limit that an error names, and `tools/stack-depth` passes for x86-64 again.
- **Give `std::any::type_name` real names without refusing a type.** It says `<type>` for each, since a real name
  comes from a `T: Any` witness and Rust lets generic code call it with no bound (as `danger-rt/src/check/audit.rs`
  does) and in constants. So `type_names`, `dyn_ids`, and `raw_memory` of `rattle/rattle/tests` don't print what they
  expect. Asking for `T: Any` made them pass at `6eb47ed97`, and `danger fast` then refused Danger itself. Done when
  those three pass and Danger builds.
- **Run every test program on the ARM64 backend.** `upcasts`, `dyn_ids`, `type_names`, `boxed_number`,
  `objects`, `unions`, and `first_programs/bank` (plus 19/19 standalone `first_programs/*`) now compile and
  match `expected.txt` on `arm64-macos` (`6eb47ed97`), but nothing runs the full `rattle/rattle/tests`
  suite on Linux aarch64 yet. Done when a script compares each program with its `expected.txt` under
  `qemu-aarch64` and all agree.
- **Prove a program that Rattle's ARM64 backend builds.** `--verdict --backend rattle --target aarch64` is
  refused: the toolchain compiles there with `--unproved`, and `arm64_validate.rs` looks only at the shape of
  the machine code. Done when the program's MIR is proved, the executable is compiled from that MIR, and an
  unsound `unsafe` block is refused as on x86-64.
- **Install a native aarch64 Rattle.** The toolchain in `~/.danger/toolchain/aarch64-unknown-linux-gnu`
  (0.1.28, git_rev 2ba2d2ab) is an x86-64 static binary that this aarch64 machine runs under qemu. A
  native build from `dev/aarch64-native.sh` (stage 1 and stage 2, about 20 and 33 minutes on 8 cores under
  qemu) was started in a worktree at 48f2ad83c and left with a partial `build/aarch64-seed/tree` (1.7 GB),
  not installed. Done when the native toolchain is installed, the MIR explorer agrees with `--explorer
  local` on the examples, and the time `danger check` saves through it is measured.
- **Finish RISC-V.** `--target riscv64` builds with the LLVM backend and has run only under `qemu`. It has no
  verdict, no unwinding, no foreign code and no stack probes, and nobody has checked its fences against the
  memory model. `docs/new-target.md` has the list. Done when its table has no gap for RISC-V.
- **Emit NEON instructions for the aarch64 intrinsics.** All 210 intrinsics in
  `library/core/src/arch/aarch64.rt` (lane-wise add/sub/mul/compare, signed/unsigned/float min/max,
  saturating add/sub, widen, MLA/QDMULH, across-vector and pairwise `v*`/`vp*`, `vtbl2`/`vqtbl2`,
  64- and 128-bit `vuzp`/`vzip`, `vld1q_dup`, `x2` pair loads/stores, rev/hadd/tst/bsl, and all
  `vreinterpret*`) now lower directly to native AArch64 NEON LLVM IR/intrinsics in
  `mir-llvm/src/emit/arch.rs` (210/210 coverage), and `bench/compute/simd_scan.rs` passes
  differential execution against `rustc -O` on Apple silicon. Both AES round pairs join them:
  the decrypt pair (`vaesdq_u8`, `vaesimcq_u8`) and the encrypt pair (`vaeseq_u8`, `vaesmcq_u8`),
  whose operand XOR lands before the byte transform the same way AESD's does, so lockzippy's
  model builds its AES-256 encrypt on the rows (`crypto.aese`, `crypto.aesmc`) beside the
  decrypt rows and the arch_probe fixture prints identical lines from the rustc, rattle and
  llvm builds of its FIPS-197 C.3 and SP 800-38A F.2.5 rows. Remaining: compare `qemu-aarch64`
  runs of `bench/` under the Rattle ARM64 backend against the LLVM backend, and unfeatured
  callers still fall back to the portable AES bodies where `aes` is absent on the taker.
### Checker

- **Scenarios as a construct.** A model of several mechanisms selects one with `param SCEN`, `dormant`
  procs and `SCEN != k ||` on both sides of each claim ([docs/host.md](docs/host.md#scenarios)). A
  `model NAME { run p, q; }` that starts only the procs named, and claims scoped to a model, would drop
  the guards and the idle procs. Done when host_fixed.dg's nine scenarios need no `SCEN` guard.
- **A cheaper `faults`.** Each call of an effect with `faults` branches three ways, so a model with
  faults on every Keeper and S3 request has about three times the states per request (host_fixed.dg's
  `lanes` scenario: about 100 million). Done when a scenario can turn off the faults it does not test,
  or a reduction merges a lost request with the same state reached by the request never sent.
- - **Admit across plan handles in the runtime itself.** `danger_plan_share` lets the host
  say what other statements hold, but the host still sums the lanes and refills waiting
  handles. Done when one shared-lane object, opened from the executor's `share lane`,
  admits for every handle and a compiled driver replays two statements with `--shared`.

- **Guards for arrays and semaphores, and for locks written by hand.** `danger locks --header --guards`
  emits a type for each scalar mutex only; an ascending array's elements and a `Semaphore`'s units are
  checked by `--trace`, and a host mutex not made by the header is not in `danger::locks::Held`, so a
  guard cannot refuse a lock taken under it (docs/host.md, "The locks as C++ types"). Done when the
  header emits `Mutex` arrays in `ascending` order and a counted semaphore, and a hand-written mutex can
  enter `Held`.
- **Cells: traces in the model's words.** A trace of a cell shows its lowering (`lock __cg3 =
  __cell_drop_state_lock { let __w3_0 ..`, `dropper.__v_tombed` in a proof's facts), not
  `drop_state.tomb()` (`danger prove tests/fixtures/host_emit/proved.dg`). Done when a step and a fact name
  the transition, and the var by `CELL.VAR`.
- **Cells: one step per transition, and atomic wide cells.** A transition is a lock, a load and a store (3
  steps of the explorer) where the C++ is one compare-and-swap, and a cell wider than 64 bits stores its
  words one by one, so a claim can see half a change the C++ never shows (docs/host-emit.md, Limits). Done
  when a transition is one step and a wide cell's words change together.
- **Cells: prove a whole host model.** `danger prove tests/fixtures/host_emit/cells.dg` (two pools, a clock,
  a guarded wait) is still at work after 10 minutes; `proved.dg`, the cell alone, proves in seconds. Done
  when the fixture's `_refused` and `_within_` claims are proved or listed with a reason.
- **Cells in inline callbacks, and param overrides in C++.** A guarded transition in a `callback` fired
  inline under the mutex is refused (the check reads the callback's own text), and a param a cell reads is
  emitted at its declared value, not a `model { }` override. Done when both follow the model.
- **Run the Windows job object.** On Windows `danger` enters a job object that ends its children with it
  (`danger_rt::lifeline`). It compiles for `x86_64-pc-windows-gnu` and has never run. Done when a test
  on Windows kills a `danger` and sees its checker end within a second.
- **Agree on `at(..)` behind a lock.** After `lock g = m { b = 2; } label here;` a process stands at `here`, as the
  local checker says and `docs/syntax.md` means. The MIR explorer also judges a moment before it, so it reports
  `p[0].b <= 1 || p[0].at(here)` as broken. Done when it agrees with the reference of
  `crates/dangerc/tests/support/regions.rs` in the comparison of `tests/mir_agrees.rs`.
- **Compare larger models with the MIR explorer.** `crates/dangerc/src/covered.rs` refuses its pass for a
  `struct`, a `machine`, a loop or a closure in a claim, and a weak ordering beside a lock, a mailbox or a
  liveness property. One word with `seqcst` and weaker operations has runs in C++ that the explorer does
  not make. Done when `examples/two_phase_commit.dg` and `examples/termination.dg` pass with `--explorer mir`,
  and 2,000 random programs with all that they contain end without a wrong pass.
- **Tell what a long MIR exploration has run before it ends.** On dz-port's deltazippy.dg
  `danger check --explorer mir` printed nothing for its first 12 minutes (peterson.dg: 130,000 states
  in 5 minutes, and past 12 minutes with no result), and the explorer says nothing on stdout until it
  hands over its report, so `check` names the elapsed time and the bound on stderr every 10 s
  (`mir explorer, capped at N states, still running (Ns)`, or `no state cap`), with `--quiet-mir` to
  still it, and the verdict comes at the end or at `-- --max-states N` (INCOMPLETE). The state counts
  are the explorer's to stream. Done when the explorer prints its own count in the same line, so it
  reads `mir: 43,211 states in 130s (cap none)`.
- **Finish pl.dg's insert scenario.** `--model insert --no-liveness` is past 37M states, at about 90 B a
  state, unfinished. Done when it finishes in minutes on 8 cores, with reduction or a smaller model.
- **Check liveness of shape-mod pl.dg.** `lc/pl.dg` (the default scenario) with its `settles` claims
  does not finish in 2M states. Done when it finishes in minutes: the liveness benchmark beside the safety ones.
- **Shares re-ask claims the search has already settled.** Every expanding thread asks every
  invariant of each successor it makes; a claim `decide` has retired (broken or panicking,
  `asked_invariants`) is still asked and only its verdict use is skipped. Done when the shares read
  the settled set (a stale read may only re-ask) and a model whose claim fails early stops paying
  for it on every later state.

- **The MIR explorer checks the MIR that `--lib --backend llvm` ships.** The archive names the MIR it
  was compiled from (`.danger.mir`), but the MIR explorer's `rattle mir --danger-model` refuses
  `#[model]`, `#[native]`, `param` and `model {}`, so no hosted library has a checked MIR to compare
  with. Done when the explorer takes them and `danger build --lib` refuses a shared function whose
  explorer MIR digest differs from its native one.
- **Branch protection without nightly.** A `--lib` archive for aarch64 carries BTI and PAC by building
  the standard library with a nightly `cargo -Zbuild-std` (`crates/dangerc/src/protect.rs`), once a
  compiler, about a minute. Done when it needs no nightly toolchain (a stable `-Zbranch-protection`, or a
  protected std that Danger ships), and when the llvm backend sets `branch-target-enforcement` too.
- **Seal `--lib` archives on every platform.** `danger build --lib` makes every symbol but the
  Danger C ABI and root-crate `#[no_mangle]`/`#[export_name]` exports (including macro-expanded ones)
  local (`crates/dangerc/src/staticlib.rs`, `tests/lib_symbols.rs`), writes `LIB.exports` and `LIB.h`
  beside the archive for ELF and Mach-O (via `ld -r -exported_symbols_list` + `libtool -static`),
  tested by hosts linking two libraries; Windows COFF still refuses. Done when COFF seals with an
  equivalent and is tested by a host that links two libraries.
- **The plan runtime with errors instead of traps.** `danger plan --emit-runtime --emit obj` makes the
  machine a freestanding object (`crates/dangerc/src/cabi.rs`), but a NULL from `danger_plan_alloc`
  still traps the process. Done when allocation failure marks the handle failed and returns NULL or
  -1, as a bad reply does.
- **CET for x86-64 C objects.** A `--functions` object for x86-64 has no IBT or shadow-stack note.
  Done when `-Zcf-protection=full` (nightly) builds it and the core it links, and the build checks the note.
- **C-form slices convert struct items item by item.** Since the slices and array references cross
  as the callers' own items, parameters of scalars pass with no copy (`cabi.rs`). A slice of
  structs or enums would need a conversion into a copy the freestanding crate cannot allocate, so
  such a parameter is refused by name, and a file whose export chain reaches a struct with a
  `Vec` field is, too (the lane then refuses the whole crate: lzippy's `RangeEncoder`, xzippy's
  `Rcw`, bzippy2's `BwtScratch`, lockzippy's `Sha256` keep their dz-port codec files out of the
  freestanding lane today). Done when a `no_std`-safe item-wise conversion exists for the shapes
  that need one, and those files export.

- **Host locks: order by a key.** `ascending` orders an array by index only. Done when an array's
  elements can nest by a key the model computes (a partition id, a part name), with the same
  compile-time evidence as an index. A plan's `share lane .. semaphore(NAME)` is counted in
  `danger locks --plan`, but its statements are not processes of the model, so `danger check` does not
  see the units they hold: model them as a proc that acquires up to the capacity when that matters.

### Prover

- **Semaphore flags in a large model.** A semaphore's `NAME_conserved` counts each acquire's units by
  a flag of the acquiring thread (`__dg_holds_N`, a timed acquire's `__taN`). The prover must find
  that the flag is false wherever the thread stands outside the acquire, and in a model of thirty
  processes it does not (host_fixed.dg's `lanes`, `leases`, `drop`, `shutdown`, `merge`). Done when
  the lemma reads where the thread stands, as the holder forms do, and those models prove it.
- **The model's values for the params a scenario pins.** `danger prove --model M` holds the params
  that the `start`s read and leaves the rest symbolic under the unnamed constraints, so a claim that
  depends on a value M sets (host_fixed.dg's `merge` sets `LOCK_TIMEOUT = 5`) is not proved. Done when
  a model can say which of its values a proof keeps.

- **Prove the host forms without lemmas.** `danger prove` reads the host forms, follows the idle
  clock and `danger_rt::quiet()` soundly, and proves `P leads_to Q within K ticks` (docs/host.md).
  `proved.dg` proves `ready_cv_lost_wakeup` with one lemma over `CV.sleeping(P)`, and `clock.dg`
  proves `zero_time` with none. Left: the plain facts do not find why a notify cannot be lost, and
  `backstop.dg`'s claims stay open: the timer, the wake reasons and the registration are bits of one
  word, and the facts about them that the search tries are not inductive. Done when the host state is
  words the facts can name one by one (a flag per reason, a counter per timer), `lost_wakeup.dg` and
  `backstop.dg` prove with no lemma, and a `machine` needs no `me`. The lock ranks refuse a model with
  host waits, whose `lock __host until` is no lock wait; an argument that a condition variable's wait
  ends (a notify or a timer to come) would let them settle `deadlock` there too.

- **Prove pointer attributes at each lowering site.** A verified Rust contract can now
  emit a fresh file with `danger check FILE.rs --prove --output NEW.rs`. LLVM still needs
  allocation and disjointness evidence before attaching `inbounds` to projections or
  `noalias` to indirect arguments. Done when the before-allocation case in
  [the proof track](docs/proof-track.md) keeps defined behavior and positive controls
  produce the justified attributes.

- **Kill mutants of a step function in seconds.** `audit --mutate` now keeps one persistent Z3 solver
  per worker (`push`/`pop` with script truncation), shares the settled base `Terms` across mutants,
  re-steps only processes whose call cone reaches the mutated function, checks 0- and 1-step kills
  directly, runs bounded multi-step BMC (`2..=4` steps) before falling back, handles coarse-lock
  deadlocks without falling back, and supports `--spec`. Remaining: benchmark on the 5,000-mutant
  downstream step-function module (`not measured` here).
- **Evidence for a whole answer.** An `unsat` of the built-in solver comes with a derivation that a separate checker
  replays, but only from the clauses on. That the clauses say what the question says, after simplifying, substituting,
  expanding arrays and turning words into bits, and that a clause from integer or array reasoning is true, is tested
  (`docs/formal-induction.md`, "What a proof rests on") and not proved. *Done when* each of those steps leaves evidence
  that a checker with none of the solver's code replays against the question as it was asked, a saved proof can be
  checked so, and a fault put into any of them makes that check fail.
- **`expect` says for which sizes a claim is proved.** `expect => proved CLAIM;` is met by a proof for the model's own
  sizes as well as by one for every size, so a change that makes a proof weaker passes every example. *Done when* an
  `expect` can ask for a proof at every size, the examples that have one ask for it, and `danger test` fails if it is lost.
- **Prove large models in seconds.** From an empty cache, `prove --fresh` takes 31 CPU-seconds for
  `paxos.dg`, 118 for `termination.dg`, 80 for `two_phase_commit.dg`, 49 for `gzippy_ring.dg` and 23 for
  `mpmc_queue.dg`, which on eight busy cores is 9, 31, 24, 11 and 9 seconds. `prove --check` takes 5.1, 7.2, 5.4, 0.9
  and 3.8 CPU-seconds, there 1.1, 1.4, 1.3, 0.3 and 0.7 seconds. Attempts that choose facts to save still find
  hypotheses by trial, over words: the few that a proof over integers rests on leave too little to choose
  from, and the files get longer facts. About two thirds of the work is z3 and most of the rest
  the built-in solver, half of which goes to making the clauses of a question. To measure this, give each run a new `DANGER_SHARED_DIR` and `DANGER_TARGET_DIR` and a new
  folder for the program. Most of what is left goes to attempts that spend their whole limit, and to asking which facts
  each step rests on once a proof is found (`saved/reduce.rs`). A repeated recheck takes 0.01 CPU-seconds
  for `gzippy_ring.dg`, 0.1 for `mpmc_queue.dg` and 3 for `termination.dg` and `two_phase_commit.dg`: each
  attempt builds the model and reads every claim at every step again, though z3 is not asked. With
  panic and deadlock proved too, that takes 17 for `two_phase_commit.dg`, over half of it under
  `Eval::messages`. An unchanged `prove` is answered in milliseconds. Tried
  without gain: ending a step at the first guess it refutes; asking the built-in solver
  for a verdict and a core at once; sparing z3 the kept questions that it answers again
  before a new one (under 1% of the wait); not asking the built-in solver again about a claim where it gave up; reading a
  claim once for all cells where it has no quantifier over them; and a third of the limit for z3's first try (8% fewer
  units for `termination.dg`, no less time, and other facts); in a check, asking z3 before the built-in solver, giving
  the latter a third of its limit, or putting 4 to 48 small questions to z3 as one, which takes from a third less to
  two thirds more of its time. What stands in the way: a check of `paxos.dg` or
  `two_phase_commit.dg` spends about half a second building the steps and reading the claims at each
  (`infer/each.rs`) before most questions are asked, and the one attempt that proves the claims of `termination.dg` takes 13 s
  on a busy machine, nearly half of it to choose the facts to save. A search is a chain of
  attempts that mostly has one question in flight, so what shortens it is to run attempts beside each other
  (`Attempts::go_ahead`), and the sum of the time of its questions does not tell what it waits for. Tried without
  gain where facts are chosen or a file is written: asking over integers first and giving each try to drop a fact at
  most twice the work of the proof. A core over integers there gives more and longer facts. Nor does it help to try the next facts to drop while
  the slowest of eight is still out. About half the CPU time of `two_phase_commit.dg` and a third of that of
  `termination.dg` is Danger's own and not z3's; another allocator (jemalloc), larger `MALLOC_*` thresholds and huge pages
  make neither faster. Those two take 75 and 115 CPU-seconds, so on eight cores only less work gets them
  under 10 s. On a busy machine with 24 threads, with one attempt at the declared and the built-in claims together,
  `termination.dg` takes 20 s where it took 33, and `two_phase_commit.dg` 13.6, `gzippy_ring.dg` 12, `paxos.dg` 9.4
  and `mpmc_queue.dg` 7. For most of that time only one or two cores are busy: `two_phase_commit.dg` needs 38 CPU-seconds, so what
  waits for what matters more than any one question. The first 11 s of the former two go to that one attempt, 3 to 4 of them to choosing the facts to
  save, and the rest to proving the claims again from the file. The attempt at the built-in claims of `termination.dg` with numbers that wrap spends its whole limit, 7 to 9 s,
  and proves nothing. Once its guesses are settled, 0.2 s of questions leave overflows open at 17 lines, but
  not panics or deadlocks, so to end it there would give up proofs of those that outlive an overflow. Not every overlap helps: starting both attempts
  with guesses at the built-in claims at once in a program with mailboxes (without them it does help, see `beside.rs`),
  or those claims while the chosen facts are rechecked, makes
  `two_phase_commit.dg` or `termination.dg` slower, since the attempt beside them keeps the cores busy already. Nor does sifting the plain guesses during
  the first attempt: `termination.dg` gains 2 s and `two_phase_commit.dg` loses as much. Asking z3 for a core
  first without mailboxes finds the proof of `mpmc_queue.dg` a fifth to a third sooner, but it repeats
  facts between claims, and each recheck from scratch then takes a twentieth longer. Nor does it help to leave out the
  check of the facts to save with numbers that wrap where the search already failed at that: over five pairs of runs
  neither `termination.dg` nor `two_phase_commit.dg` got faster. The largest single cost in Danger's own code is
  `Sat::propagate`, 22% of it for `termination.dg` and 7% for `two_phase_commit.dg`, so a faster one saves at most
  about 7% and 4% of all CPU time. On an idle EPYC 7282 (`solvency`, fresh prog/`DANGER_SHARED_DIR`/`DANGER_TARGET_DIR`,
  Z3 5.5.0), `prove --fresh` takes 18.89s/65.7u (`paxos`), 37.30s/169.9u (`termination`, rc=2), 28.36s/83.3u
  (`two_phase_commit`), 17.56s/78.7u (`gzippy_ring`, rc=2) and 22.04s/58.9u (`mpmc_queue`, rc=2) on 8 cores
  (18.33, 33.13, 27.47, 16.03, 21.55s on 16 cores); `prove --check` takes 2.41s, 1.83s, 1.31s, 0.47s and 3.68s
  on 8 cores (2.06, 1.37, 1.18, 0.48, 3.40s on 16 cores). Key idle `--check` bottlenecks: `focus()` spends 434 ms
  (`paxos`) and 497 ms (`two_phase_commit`), `mpmc_queue` hits a serial 2.44 s `Unknown` pair (`1059+1380 ms`),
  `termination` spends 1.12 s retrying open `overflow Wraps`, and `z3`'s `ast_manager` setup takes 7.5% of
  `two_phase_commit --check` CPU. On `16877dca5`, with
  24 threads of which about half were taken, the best of four runs takes 17.4 s for `termination.dg`, 11.4 for
  `two_phase_commit.dg`, 9.9 for `paxos.dg` and 8.7 for `gzippy_ring.dg`. The declared claims of `termination.dg` are proved
  after 15 of 21 s in a traced run. The rest is three attempts at the built-in claims, each of which starts from what the
  one before found, so they cannot overlap: the second asks with numbers that wrap and leaves 10 claims open after 4 s, and
  the third spends its limit. Tried without gain: letting z3 answer what is needed before what is only asked ahead, though
  35 to 39 threads share the 24 for three of those seconds; building terms from smaller nodes; adding every broken
  fact to a question after 3, 6 or 10 rounds; and a lower limit for each try to drop a fact, a half to a tenth, which makes
  the file of `termination.dg` up to 5% longer.
  All of the
  above is with Z3. On `e6189f005`, where the built-in solver answers everything, back to back on a busy machine with the last
  build that had Z3 (`2bf92f87f`), finding takes 25.9 s for `paxos.dg` where it took 9.9, 32.2 for `two_phase_commit.dg` (14.5),
  24.7 for `termination.dg` (19.8), 37.6 for `gzippy_ring.dg` (10.7), and over 125 for `mpmc_queue.dg` (5.2). Checking takes
  1.3 s (2.9), 0.7 (0.9), 0.6 (1.0), 0.24 (0.27) and 2.9 (1.1). Most of the time of `mpmc_queue.dg` is in `lia.dg`, in
  `check_real` and arithmetic on `BigRat`. To ask about panics and overflows beside the claims also where facts are to be saved
  gained 0.3 to 0.5 s for `two_phase_commit.dg` with Z3, and nothing that can be told from noise without, so try that again
  once the solver is faster. Since `932d6d7cd` the search gives the solver less work for a question over integers, and
  `two_phase_commit.dg` takes 16.1 s where it took 28.4. `paxos.dg` gains nothing by that: its slow questions over integers hold, and
  words tell them no sooner. What is left is mostly the next request.
  Since then the solver is faster, a search asks quick questions about divisions, and the steps before an answer are asked about side
  by side, with the measure in the file. With a dozen of 24 threads taken, finding takes 13 s for `paxos.dg`, 14 for
  `two_phase_commit.dg`, 20 for `mpmc_queue.dg`, 23 for `termination.dg` and 24 for `gzippy_ring.dg`, and checking 1.1 s, 0.6, 2.7, 3.3 and 0.65.
  The last three prove a promise too, which they did not when the numbers above were taken. In a check of `termination.dg`, 2 s of
  the 3.3 are questions about the steps before the answer: most are first asked over integers, which give up at 100,000 units
  after 0.15 s, and the last waits for a second try with the room in a mailbox. Tried without gain: 5,000 to 30,000 units for the first try over
  integers, which makes `termination.dg` slower.
  Since `6115759eb` what is likely to prove an answer is tried while the first try runs: `mpmc_queue.dg` 22 s to 16.6, and
  `gzippy_ring.dg` 25 to 21. Since `1930b0351` a claim's questions wait for no other claim: `paxos.dg` 17 s to 10.8 on a busy machine.
  What is left: in `two_phase_commit.dg` settling the guesses takes 6 s and what to save 2.5, one after the other, with 3 to 6
  threads asking; in `termination.dg` the attempt at the built-in claims takes 13 s before the one at the answer starts its 8.
  Done when finding takes under 10 s and checking under 1 s on an idle machine.
- **Say the same of a failed proof on a busy machine.** `prove --fresh` of `postgres_deadlock.dg` mostly says that `grant_mask_mirror`
  is not inductive across a step, and in one of six runs, beside two others, that a count could not be read. The verdict is the
  same. Which attempt's reason is told must not depend on how long the attempts take.
- **Answer questions over integers as fast as Z3.** Of the questions over integers that a search puts to the solver, every
  second to fourth one, each asked by itself, takes the built-in solver 23.1 s for `paxos.dg` where Z3 5.5.0 takes 5.9, 39.0 for
  `mpmc_queue.dg` (8.1) and 26.6 for `two_phase_commit.dg` (7.1). The worst take 10 to 45 times as long: 4.24 s and 0.09 for one of
  419 KB. No two answers contradict each other. On the machine where most agents work, the six slowest of each are in
  `/mnt/bixby-cache/danger-agents/slow-questions`, to run with `danger z3 FILE`. `mpmc_queue.dg` no longer ends within
  125 s for this. Done when none of the three takes longer than with Z3. The proofs of a storage engine that
  took 3.6 to 13 times as long as with Z3 at `472e03ef9` (in CPU seconds, 729 where Z3 took 56.8, 515 (118.9) and 108 (29.9)) take
  74.2, 24.5 and 18.2 at `1727026b7`, and 36.9, 15.6 and 17.6 since `942d007e2` divides numbers of more than 128 bits a limb at
  a time and reduces sums and products of fractions as GMP does. What is left of their time is mostly pivots in `check_real`.
- **Prove `deadlock` for a large spec whose actions are always enabled, or say the limit was spent.** In a 380 KB spec (`stage_refine_full.dg`,
  `--spec StageRefine`) the lone action `round` has no `when`, yet `prove` warns "`deadlock` is not proved: nothing shows that some process can
  step while a `round(1, 1, 0, 0)` waits"; with `round` deleted, every claim proves (`stage_refine_without_round.dg`; `staged_copy_full.dg` is alike).
  I guess a work limit is spent silently. `accept deadlock: "..."` is refused in a `spec` ("expected `var`, `action`, ..."), and a lemma that `round` is
  always enabled does not help. Not minimized: arrays of 64 and 120 chained step calls in one action prove `deadlock`. Files: `tmp/astra-concurrency/bm-work/upstream-repro/` of the SMT repo. Done when `deadlock` proves, or names the limit, and a spec may `accept deadlock`.

### Records and lints

- **Ask the guards of the MIR explorer.** `danger check` reports an invariant `!G || C`, a
  `transition`, and a `forall` over processes (`forall p in w { !p.done() || .. }`) whose guard no
  state or step reached (`UNTRIGGERED`), and `leads_to` whose left side none did; `danger prove`
  reports proved claims whose guard is unsatisfiable. Only `--explorer mir` is not yet asked.
  Done when the MIR explorer reports the same untriggered guards.
- **Cover goals of the MIR explorer.** `cover` goals are asked by `danger check`, `danger audit`, and
  `danger prove` (which reports unreachable goals); only `--explorer mir` does not yet ask them. Done
  when the MIR explorer answers for goals as it does for claims.
- **Resumable and distributed checking.** Local resumable checkpointing (`--checkpoint` / `--resume`) now saves state, discovery log, packed rows, and liveness graphs across stops (`--max-states`, slow storage, and disk limits), and hash-partitioned sharded safety checking (`--shards N` or `--shard K/M --shard-dir DIR`) distributes BFS across processes or machines over a shared directory with cross-shard counterexample reconstruction. Remaining work: S3 spill/checkpoint targets and sharded liveness checking.
- **Shape-parametric proofs.** Done when a loop claim is proved for every N (by symmetry or by
  induction over the shape), so that the production shape is no separate splice.
### Proof lockfile, bisect & adversarial contract audit
