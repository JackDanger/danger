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
  290 ms in a package of 600 modules. Done when `tests/edit_speed.rs` holds such edits to 100 ms.

### Superset of Rust and Rattle

- **Structs of a program's own that end in a slice.** `&Row<[T; N]>` does not coerce to `&Row<[T]>`, for
  `struct Row<T: ?Sized> { number: usize, seats: T }`, and `&Row { number, seats: *b"ab" }` is not a
  `&Row<[u8]>`. The compiler refuses both, since it writes `Row<[T]>` and `Row<&[T]>` as one type and the
  pointer has no length. Up to 0.3.2 it took the first and read the array as an address and a length. It still
  does so for `N` = 0, which `ndarray` needs and never reads: `lent.seats.len()` is then a wrong number. Done
  when the pointer is wide, as one to a struct that ends in a `dyn` is (`core/src/object/tail.rt`),
  `rattle/rattle/tests/errors/missing/slice_tails.rs` builds, and so does a package that uses `bstr`.
- **Build tokio 1.55.** `Pin::as_deref_mut` is now implemented across `core` and `alloc` (`89359d92b`),
  unblocking tokio 1.55.1; `scripts/test-hosted-panics.py` still pins 1.52.3. Done when that script is
  bumped and passes with the newest tokio.
- **A panic of the library's core carries Rust's type of payload.** `unwrap()` on `None`, an index out of range
  and an overflow unwind with a `String` (`panic_from_core` in `std/src/rt.rt`). Rust gives a `&'static str`
  when the text is fixed, and its text for an index or a range names the numbers. Done when
  `unwind_payloads.rs` covers each, and prints what rustc's build does.
- **Unwind out of an `async` function on Rattle's back ends.** With `panic = "unwind"`, a panic in a future's `poll`
  aborts there and unwinds with LLVM: `codegen/baseline/src/unwind.rt` and `arm64/src/emit.rt` make
  `Role::LeavesPoll` a barrier. They have to finish the future and drop what it holds, as `polling_call` in
  `mir-llvm/src/emit/unwinding.rs` does. Done when `ASYNC_ABORTS` in `crates/dangerc/tests/unwinding.rs` is empty.
- **Unwind out of every library callback.** With `panic = "unwind"`, a panic of a program's closure or impl aborts
  the program where the library's `unsafe` code calls it: `sort_by`
  (`tools/mir-llvm/tests/programs/unwind_std_sort_by.rs`), `Vec::clone`, `dedup_by_key`, `array::from_fn`, the
  `Ord` of a key in a `BTreeMap` or `BinaryHeap`, the initializer of a `thread_local!`, the body of `thread::scope`
  and a `Drop` that panics inside a `Vec`, `Box` or `Arc`. Rust catches each. `LocalKey::with` shows a way that
  needs no proof (`docs/unwinding.md`). Done when each is a case of `scripts/test-hosted-panics.py`.
- **Unwind past a type that nests over 64 deep on Rattle's back ends.** A panic under `collect` of a type 100 levels
  deep aborts there, and rustc's build unwinds: `concrete_to_unwind_type` and the functions like it stop at depth 64. A
  flat list in place of the tree `ConcreteType` needs no limit. Done when `unwind_deep_types.rs` passes at 400 levels.
- **Less stack for the AArch64 compiler.** `tools/stack-depth/arm64.sh` counts 64,047,520 of the 67,108,864 bytes that a
  thread has, nearly all of it 8,000 frames of `emit_body`, so a little more in that frame fails the check. Calls and
  bulk copies in functions of their own made the frame 3,744 bytes. Done when half of the stack is free.
- **The same bytes from the same source with unwinding.** Two native x86-64 builds of `unwind_catch.rs` with one compiler
  differed. The cause is not known. Done when a test builds it twice and compares.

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

- **An `expect` of a break that is not the first.** `expect [bad] => violates second` fails with "expected violates second, got
  violates first" when a state breaks both claims, since the search ends at the first claim it finds broken. So a model cannot hold a
  weak claim to its own variant beside a stronger one. Done when such an `expect` passes if some run breaks `second`.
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

- **Guards for semaphores, and for locks written by hand.** `danger locks --header --guards` emits a
  type for each mutex and each element of an array of mutexes (`danger::locks::element::<lock>`), but a
  `Semaphore`'s units are checked by `--trace` only, and a host mutex not made by the header is not in
  `danger::locks::Held`, so a guard cannot refuse a lock taken under it (docs/host.md, "The locks as C++
  types"). An ascending array's elements nest in `Held` with no check of their index order at run time:
  `--trace` judges it. Done when the header emits a counted semaphore, a hand-written mutex can enter
  `Held`, and an element knows its index so that `Held` refuses a descending pair.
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
- **The MIR explorer's beat names the bytes it keeps.** The shards of `--shards N` now share one spill
  cap (`DANGER_STATE_DISK_SHARDS`, `check/history.rs`), but the MIR explorer's `still running` line, every
  10 s while it says nothing else, names only the time: a run that grows toward the memory or disk of the
  machine looks the same as one that does not. It may run on a build host, so the bytes must come from
  the run itself. Done when the beat names the memory and the disk the run holds.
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

- **Prove an action whose parameter takes listed bools.** `danger check` accepts `action a(x in [false, true])`, and `danger prove`
  says "nothing says the integer type of `x`". Done when it proves `invariant t: b || !b` of a spec with that action.
- **Semaphore flags in a large model.** A semaphore's `NAME_conserved` counts each acquire's units by
  a flag of the acquiring thread (`__dg_holds_N`, a timed acquire's `__taN`). The prover must find
  that the flag is false wherever the thread stands outside the acquire, and in a model of thirty
  processes it does not (host_fixed.dg's `lanes`, `leases`, `drop`, `shutdown`, `merge`). Done when
  the lemma reads where the thread stands, as the holder forms do, and those models prove it.
  Tried: reading a plain acquire's units from the thread's position and a timed one's from `__taN`
  between its `let` and its block (`__dg_holder(3, ..)`) proves `lanes_conserved` in `merge` and `drop`
  and `bg_lanes_conserved` in `merge`, with no fact. It was not kept: the declared claims then prove with
  so little work that the built-in claims' budget (`AS_HARD` times it, at least `AT_LEAST`, beside.rs)
  no longer proves `overflow` in tests/locks.rs's `RANKED` (it does with ten times the work). The timed
  acquire's wait still lets the search pick a state where `__taN` is set before the take (`lanes`,
  `leases`, `shutdown`). Both want the budget of the built-ins not to shrink with an easier proof, and
  the wait's steps to say `__taN` is `false` until the take.
  Since: a local that every path last set to a literal (or to a local that held one), or that an `if` on
  it has just tested, is known at each place with no fact (steps.rs `literals`), so `__taN` is `false` in
  the timeout's branch and after the release. Not before its `let` on a first pass: with each local known
  as zero at the start, `lanes_conserved` proves in `merge` and `drop`, but a run that reaches a panic is
  then no longer found to be one (`formal::control::tests::a_panic_is_ruled_out_or_reported_by_line`
  says "the step may panic"), so that was not kept. Still open in `lanes`, `leases`, `shutdown`, `merge`
  and `drop`, stuck at `insert`'s `label wants_lane` with `__ta0` unknown, or inside the timed wait:
  `insert.at("after `lock __h = __host`", 1) && insert.__tw0 && LANES > 2 && lanes == 1`, which leaves
  `lanes == 0` with `__ta0` not yet set. Wanted: a local not yet declared on a path is its zero for the
  proof and for the search that confirms a run alike; and the take of a timed acquire in the step whose
  wait ends (the wait's `__tw0` and the take that sets `__ta0` are separate steps now).
- **Prove host_fixed.dg's progress claims.** Shipped: a property is searched for in full while a declared
  claim is open, with that claim assumed and named in `given`; one whose answer the scenario's held params
  make true (`SCEN != 3 || ..` in `--model shutdown`) is proved with no search; a started process waits for
  its starter; `p.after(LABEL)`. So in each model only the properties of its own scenario are left, and
  each of them comes back "the search for a measure spent its work limit", with the default budget and on
  64 cores of Batch (smtci run 20270102T131246-a03f): `lane_wait_bounded` (lanes, leases, shutdown),
  `deactivate_bounded` (merge), `retry_bounded` (session), `watch_wakes_waiter` (watch),
  `statement_returns` (runtime), `drop_sync_bounded` (drop), `shutdown_progress`, `loss_returns`,
  `shutdown_completes` (shutdown), and `callbacks_delivered` in all eleven. In `session` every declared
  claim is proved and `retry_bounded` still spends the limit, so it is the measure search, not the
  open claims. `callbacks_delivered` is `eventually keeper_events.queued() == 0`, which the first state
  answers in every model that fires nothing before it (`Promise::once`), and it still spends the limit
  over a system of about 30 processes and 60 claims. Wanted: (1) an `eventually P`
  that the initial state answers for every value of the params is proved with no search, as
  `held_answer` does for held params; (2) a measure search whose work does not grow with processes that
  the promise's measure never reads (the `alloc` loop of `retry_bounded` is `RETRY_BOUND - alloc.attempt`
  over the one process and the locks it waits for); (3) `prove --only NAME` accepting a property, so
  one can get the whole budget. Done when each of the ten proves in the models that run it, with
  `decreases E1, E2, ..` where the inferred measure is not found.
- **The model's values for the params a scenario pins.** `danger prove --model M` holds the params
  that the `start`s read and leaves the rest symbolic under the unnamed constraints, so a claim that
  depends on a value M sets (host_fixed.dg's `merge` sets `LOCK_TIMEOUT = 5`) is not proved. Done when
  a model can say which of its values a proof keeps. Also `shutdown` and `leases` set `LANES = 1`, and the
  states that break `lanes_conserved` and `loss_releases` there have `LANES == 30` or `LANES > 2`.

- **A cell transition's read under its lock.** A cell transition is lowered as `lock __cell_X_lock {
  let __wN = load __cell_X; .. if GUARD { .. store __cell_X = ..; } else { aux { __rf_X_T = true; } } }`,
  and the prover knows nothing of `__wN`, `__v_*` or `__n_*` at the places inside. host_fixed.dg's
  `shutdown` states the order of `lifecycle` by hand (`lemma lifecycle_order`, over `after(LABEL)`), and
  with it the five `lifecycle_*_refused` claims and `shutdown_once` prove, but not from run to run alike:
  with a few more facts of the literal kind they did not (smtci 20270102T121656-794a), stuck at the
  `store` of `try_stop_admission` with the guard's `__v_phase <= 1` unknown. `drop` and `persist` have no
  such lemma, and their `drop_state_*_refused` and `persist_state_*_refused` stay open. Wanted:
  while a process holds the cell's lock, a word it loaded under it equals the cell's word (every write of
  it is under the lock, which sema already holds), or a transition that is one step. Done when
  `lifecycle_*_refused`, `drop_state_*_refused` and `persist_state_*_refused` prove in `shutdown`,
  `drop` and `persist` with no lemma about the phase.
- **What a deactivated task is, past its `deactivate`.** host_fixed.dg's `shutdown` needs two lemmas to
  say that past `deactivate sync_task` the task is neither active nor running (`sync_stays_off`,
  `tasks_stay_off`, at labels put there for them), and `drop`'s `sync_task_within_working_set` and
  `merge_task_within_working_set` have none and stay open, stuck at `store __anchor_working_set = true`
  with `__host[35] == 0`: the word of the task that the earlier `deactivate` set. Wanted: an emitted
  lemma per task that, past a `deactivate T` of a process and until something schedules `T` again,
  `!T.active() && !T.running()`. Done when the `*_within_*` claims prove in `shutdown` and `drop` with no
  hand lemma.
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
  downstream step-function module (`not measured` here). On that module a mutant of `gc_pair_step` is
  `undecided` ("an array element that is not a word", DeleteDecision's line 1068), and a spec whose
  claims never call the mutated function reports every mutant `unreached` rather than refusing the pair.
- **Evidence for a whole answer.** An `unsat` of the built-in solver comes with a derivation that a separate checker
  replays, but only from the clauses on. That the clauses say what the question says, after simplifying, substituting,
  expanding arrays and turning words into bits, and that a clause from integer or array reasoning is true, is tested
  (`docs/formal-induction.md`, "What a proof rests on") and not proved. *Done when* each of those steps leaves evidence
  that a checker with none of the solver's code replays against the question as it was asked, a saved proof can be
  checked so, and a fault put into any of them makes that check fail.
- **Find the helper facts of a ticket lock faster.** `check --prove` on a `u64` ticket lock with any number of
  processes takes 2.07 to 2.38 s without a saved proof, five runs of a release build at load 3 to 5, and 0.1 s to check
  one. It took 6.5 s before its facts were among the plain guesses. Done when the first run takes 2 s.
- **Prove large models in seconds.** `scripts/bench-prove.py` measures it. On eight cores that other work keeps busy (load 11),
  `e28d8d371` takes, best of two:

  | Model | Find | CPU | Check | CPU |
  |---|---|---|---|---|
  | `paxos.dg` | 11.8 s | 72 s | 1.5 s | 10 s |
  | `two_phase_commit.dg` | 13.9 s | 67 s | 0.7 s | 4 s |
  | `mpmc_queue.dg` | 17.7 s | 100 s | 3.0 s | 14 s |
  | `gzippy_ring.dg` | 9.3 s | 42 s | 0.7 s | 2 s |
  | `termination.dg` | 27.8 s | 141 s | 4.0 s | 19 s |

  On eight cores `mpmc_queue.dg` and `termination.dg` need less work, and not only more of it at once. 80% of the CPU time is the
  built-in solver, and a third of all is `Sat::propagate`. In `termination.dg` an attempt at the built-in claims spends its limit in
  13 s and proves nothing. In `two_phase_commit.dg` settling the guesses takes 6 s and choosing what to save 2.5, one after the other.
  Since `47c83f27a` no question about what to save may cost more than 3M units, which takes `termination.dg` from 5.5-10.5 s there
  to 2.6-3.7.
  In a check of `termination.dg`, 2 s go to questions about the steps before the answer, asked over integers first.
  The built-in solver takes 77% of the CPU time of a check of `termination.dg` and 84% of `mpmc_queue.dg`; building terms takes 60%
  of `paxos.dg`'s. Saving hypotheses for more questions takes a check of `mpmc_queue.dg` from 23.8 s of CPU time to 12.4 and makes
  `termination.dg`'s slower, so it needs a rule for when. A search of `mpmc_queue.dg` makes one failing attempt of 11.3M units twice.
  Tried without gain: more threads than cores; fewer units for the first try over integers; a lower limit for each try to drop a
  fact; asking for a core at once; several small questions as one; another allocator; eight threads in place of four for settling the guesses;
  looking for the measure of an answer before the claims are proved, which takes the cores from them on eight; to save the facts that a claim was
  proved with as they are, which saves no time since each is then tried alone; starting every way to prove an answer at once, which saves `mpmc_queue.dg` 1.5 s and makes a program whose answer fails take 12% longer. Compare by the units of `DANGER_PROVE_TRACE`
  first, since times on a busy machine differ by a third. *Done when* finding takes under 10 s and checking under 1 s on an idle machine.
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

- **Components beyond one level of scalar words.** `component` (docs/formal-induction.md#components)
  proves a proc set once with `assume`/`guarantee` and uses it by a summary, but only for `shared` scalar
  words: locks, channels, cells and arrays can't cross the boundary, and a component file may not use another
  component. Done when a lock or an array can be owned and components nest.
- **Components for `spec` models.** A component is a set of `proc`s over `shared` scalars, so a `spec` whose
  actions share one packed `var w: [u64; WN]` cannot split off a part. The SMT Engine model is one (spec Engine, WN =
  1590); its record collector would be a component with `rec_collected` a `leads_to` guarantee, and
  `recgc0_live` searches 179,372,521 states whole (389 s, 64 threads). Done when a spec's actions can form a
  component that owns named index ranges (or fields) of a `var` array, with guarantees over them.
- **Liveness through a component: what is left.** `guarantee NAME: P leads_to Q;` is checked in the
  component's file and taken of every run where it is used, by `danger check`, `test` and `audit`
  (docs/formal-induction.md#liveness-through-a-component). Still open: (1) `danger prove` of the larger
  model does not rest on it, so a `leads_to` there that needs the component to move stays "not settled
  here" and only `check` settles it; (2) no `assume P leads_to Q` of the environment, so a component that
  needs the rest to make progress cannot say so; (3) no `within K` on such a guarantee, since the summary's
  steps are not the component's; (4) a run whose stem passes `P` and whose loop passes neither `P` nor `Q`
  breaks the promise, yet the search still judges claims on it, so a claim may be reported broken by a run
  the real system never takes (a false alarm, never a wrong pass). Done when prove's measure search takes
  the promises, an `assume` may be about whole runs, and the search leaves out (4).
- **A component's `leads_to` guarantee proved in its own file.** `danger prove` leaves it to `check` there too, and
  it cannot be given a measure: `guarantee lapses: live == 0 leads_to lapsed == 1 || live == 1 decreases lapser.le;`
  is refused (it names `lapser`), and the search finds none for the SMT floor lease component (clickhouse
  `danger/newengine/lease/lease_component.dg`: `check` passes in 507 states; prove says "nothing shows that some
  process can go on"). That component restates spec LeaseLife (proved) as procs, since spec Engine cannot use a
  component. Done when a guarantee takes a `decreases` over its own file's processes and prove settles it there.
- **Pool jobs count in a lane's accounting: what is left.** The pool's accounting is proved with the
  model (`POOL_busy_counted`, `POOL_queue_fits`), and so is what the queue holds: `job J(x: T) on POOL
  where EXPR` bounds the argument, asserted where it is submitted, and `POOL_queued_jobs` and
  `POOL_J_argument` carry it to the job's body, so a claim about what jobs do proves for every `T`
  (`tests/fixtures/host_exec/pool_jobs.dg`, docs/host.md#thread-pools). Still open: (1) a plain `submit`,
  which must not be rejected, leaves `panic` open unless a lemma bounds `POOL.queued()` by the submits so
  far, which takes a position for each step of the lowered `lock` (`let ok = submit` proves); (2) a
  `submit` whose argument is not a literal reads it a step before the lock, so its `where` assertion needs
  a position fact the prover may not find; (3) a parameter that two jobs of one pool share a name, or that
  the body binds again, gets no `POOL_J_argument`; (4) a lemma that counts the workers at a position inside
  an `acquire` in a job proves only at the model's `T`. Done when `POOL.submitted()` counts submits, the
  argument is known at the submit for any expression, and a count of job positions proves for every `T`.

### Records and lints

- **Ask the guards of the MIR explorer.** `danger check` reports an invariant `!G || C`, a
  `transition`, and a `forall` over processes (`forall p in w { !p.done() || .. }`) whose guard no
  state or step reached (`UNTRIGGERED`), and `leads_to` whose left side none did; `danger prove`
  reports proved claims whose guard is unsatisfiable. Only `--explorer mir` is not yet asked.
  Done when the MIR explorer reports the same untriggered guards.
- **Vacuity in `--gates --json`, and per model.** `danger check --gates --json` does not name the
  `UNTRIGGERED` claims or the `UNCOVERED` goals of its runs, so a downstream gate runs each model's base
  check again without `--gates` to read them. In a model of scenarios most findings are a claim of another
  scenario: the SMT engine's list has 143 entries, 80 of them "triggered in another model". Done when the
  gates JSON lists both per run, and a finding can be accepted for one model with a reason in the source.
- **Timed-wait backstop covers that a design never reaches.** Each `wait CV until C for T` gets a
  `cover CV_backstop` (parser/host.rs), which is `UNCOVERED` in every model of a design that never loses
  that notify (host_fixed.dg `done_cv`, `merge_released`). Done when a wait can say its timeout is a
  backstop only (and the cover turns into a `property` that the timeout is never the reason), or the cover
  is asked only under `--strict-vacuity`.
- **The guard of `A || B` is the first disjunct.** `invariant x: P || SCEN == 10` is reported `UNTRIGGERED`
  where `SCEN == 10` is what scopes it (the guard read is `!P`); `SCEN == 10 || P` is not. Done when a
  disjunct that reads only params and constants is taken as the guard wherever it stands.
- **Cover goals of the MIR explorer.** `cover` goals are asked by `danger check`, `danger audit`, and
  `danger prove` (which reports unreachable goals); only `--explorer mir` does not yet ask them. Done
  when the MIR explorer answers for goals as it does for claims.
- **Resumable and distributed checking.** Local resumable checkpointing (`--checkpoint` / `--resume`) now saves state, discovery log, packed rows, and liveness graphs across stops (`--max-states`, slow storage, and disk limits), and hash-partitioned sharded safety checking (`--shards N` or `--shard K/M --shard-dir DIR`) distributes BFS across processes or machines over a shared directory with cross-shard counterexample reconstruction. Remaining work: S3 spill/checkpoint targets and sharded liveness checking.
- **Shape-parametric proofs.** Done when a loop claim is proved for every N (by symmetry or by
  induction over the shape), so that the production shape is no separate splice. A downstream
  engine models its merge pool as a fixed 2 threads: a `usize` param for the pool's size broke
  every host prove, and 3 threads made one model 7 times larger, enough that a planted bug got
  past the search. A pool's size may now be a param: its workers are interchangeable in `check`, and its
  accounting proves for every size (docs/host.md#thread-pools). Done also when a worker set or a
  partition set of any size proves its loop claims the same way.
### Specs of a whole system

Requests from a downstream storage engine whose concurrency, retention and cost rules are written in
Danger, and whose C++ only performs effects (Keeper and S3 requests, file IO). Each is something its
agents now do by hand.

- **Contracts on a plan statement's return: what is left.** `ensures NAME on return of VALUE { runs OTHER }
  unless { A OP B };` is judged by `--shared` and by the generated runtime at each return
  (docs/plans.md#lanes-shared-by-concurrent-statements). Still open: under `--shared`, VALUE and OTHER must
  be held values or users of the shared lanes, so a statement that takes no lane cannot be named there
  (the runtime takes any plan value). Done when the replay takes every value.
- **Contracts on return in a built program: what is left.** `danger build` checks an `ensures NAME on
  return` that reads only the process's own index, locals and params (docs/syntax.md#contracts-on-return).
  Still open: (1) one that reads `shared` state is not checked in the built program, since the model
  judges it in the state of the returning step; the check could take the words it reads in that step,
  as the step's own loads; (2) the Go backend checks none. Done when both are checked.
- **Requirements of a plan's claims, and of `.proof` files.** `covers "ID"` links a `.dg` claim to a
  requirement (`danger coverage --requirements`), but a `claim NAME over PLAN` of `danger plan` cannot
  carry one, so a cost requirement (`R-P2`) shows as uncovered. Done when plan claims take `covers` and
  their gates' verdicts and serial plants count as the verdict and the caught variant.
- **Prove a wait that two things can end.** `stop S;`, `unless S` and the waits of atomic cells are emitted
  (docs/host-emit.md), and `CELL_lost_wakeup` is proved with a lemma when one thing ends the wait
  (`tests/fixtures/host_emit/stop_proved.dg`, `watch_proved.dg`). With a notify and a stop, or two stops, the
  lemma `!(CELL.sleeping(w) && waker.done())` for each is not inductive across the other's notify (stuck at the
  waiter's registration, `__host_wait`), so such a model (`stops.dg`) is checked, not proved. Done when the
  prover finds the fact itself, or a lemma in the claims' words closes it, and `stops.dg` is proved.
- **A stop per process.** A `stop` is one flag, so a model of two queries each killed on its own needs two
  stops and two waits. Done when `stop killed[Q];` and `unless killed[i]` give each process of a set its own,
  emitted as one `StopSource` type.
- **A packed cell word is hard to prove.** A guarded cell of one `u64` var proves its lost wakeup in seconds; the
  same with a `u8` and a `bool` packed in the word ran past 120 s (not measured on Batch). Done when the prover
  reads a packed var's bits as cheaply as a whole word.
- **Replay the host events, not only their names.** `danger trace check` (docs/host-emit.md) refuses an
  effect, lock, argument or name the model does not declare, and replays the lock order, but takes a `woke`
  without its `wait`, or a `transition` whose guard is false in the state the trace has reached. Done when it
  replays the cells' transitions and the waits' registrations against the model, and names the first event no
  run of the model takes.
- **A lost wakeup beside a worker that may notify again.** `NAME_lost_wakeup` is judged in every state only
  by the threads that have a last notify (docs/host.md#the-lost-wakeup-verdict). A worker, a task or an events
  thread whose code notifies has none, so beside a process that never stops the claim of such a condition
  variable is undecided, unless a run breaks it. Done when such a thread counts as able to notify only
  while it runs, or while a job, a task or a callback that notifies is queued, armed or can still be
  handed out, and the claim is settled.
- **Every emitted type records its event.** The emitted waits, notifies, stops and effects call Host hooks;
  a cell's transitions, a Task's activate/schedule/deactivate, a Job and an anchor's release do not, so a
  recorder still writes those events by hand. Done when each calls a `Host` hook (optional, as the waits'
  are) with the name `trace check` reads.
  `StopSource::stop` calls `Host::stopped` once it has woken the waits, so a trace may show a wait that a stop
  ended before that stop: call it before, or order the two in the trace, when a check reads them.
- **An effect argument of any type.** An emitted effect records `bool` and `u8` .. `u64` arguments and refuses
  the others (an array, a struct). Done when it records them in the JSON the model's type has, as `danger
  replay` reads values.
- **Tests of a decision: what is left.** `danger emit --functions --tests cpp|rust`
  (docs/cli.md#functions-that-c-calls) now tries a function of arrays or unbounded words at an input for
  each path the solver finds (all 454 functions of the engine's `protocol.dg` in about 90 s). Still open:
  (1) a struct, a `record` or a signed integer as a parameter or result, and an array passed by reference,
  are left out; (2) at most 64 inputs a function, so a step function with hundreds of decisions (the
  engine's `step_of`, 35 480 sides over the file) has most of its sides untaken: it should take the sides
  of the functions it calls from their own tests, and say so; (3) the solver is asked at its first rung
  only (`Ask::Glance`): at `Ask::Full`, the built-in solver's
  `(check-sat-using (then simplify propagate-values solve-eqs smt))` grows past 8 GB on a 148 KB question
  about `rec_gc_step` (3 614 terms, 432 decisions, arrays of 16 and 119 words), which is a bug of the solver
  to fix; (4) the model gets values only for the words it needs, so the others are pinned to 0 and asked
  again. Done when each of these is gone.
- **Budgets per element and over the rest of the state.** `budget B: V <= BOUND;` of a cell
  (docs/host-emit.md#6-budgets-the-cost-claims-at-run-time) bounds one scalar cell's counter, and the C++
  checks it in the cell's transitions. "At most one sync per partition per installed view" over `NP`
  partitions needs an array of cells (`cell syncs[NP] { .. }`, `budget B[p]: syncs <= views`) with a
  transition taken at an index, and a counted effect whose argument chooses it. A budget over `shared`/`aux`
  counters, or reading two cells, cannot be written (move the counters into one cell), and `depth` (a
  queue's or a plan's) is not watched. `danger trace check` does not replay the counts either: a trace that
  takes a transition past a budget is found only by the C++ hook. Done when an indexed budget is emitted and
  checked per element, and `trace check` refuses the first event that passes a budget.
- **Build the pinned Danger for `danger downstream`.** `danger downstream DIR --gates CMD --pinned BIN`
  (docs/cli.md#downstream) compares a downstream's verdicts under its pinned binary and this one, but the
  pinned binary must already be built. Done when `--pin REV` builds that revision once into a cache, and
  a run that reads the danger cache of the other side (`DANGER_TARGET_DIR` set by the gates) is flagged.
  Both sides inherit one `DANGER_HOME`: on SharedMergeTree's gates (0df055640 vs a2695f943) 192 pinned runs
  exited 4 ("the runtime in DANGER_HOME/crates/danger-rt is not the one this danger was built with"), so the
  preview needed a wrapper setting the pinned side's home; `--pin REV` should set it. Runs whose arguments hold
  a temporary path (`danger locks --trace /tmp/tmpXXXX/..`, 24 a side) never match: match them modulo such paths.

### Proof lockfile, bisect & adversarial contract audit
