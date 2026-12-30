# Feature requests

Where Danger works but could be better. Read this before you start on a feature, and add to it
when you finish one.

## Invariants

Per Jack, 2026-12-26. Every change keeps these or moves toward them. A request that breaks one is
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
  failure now, or tell Jack.

## Requests

### Fast build

- **Resolve only what an edit of a constant reaches.** `danger fast` resolves the whole crate again when
  an edit changes a constant, a `const fn`, an item in a function's body, or a function whose own macro
  writes items. In gzippy that takes about 150 ms, against 20 ms for other edits. Done when
  `tests/edit_speed.rs` holds such an edit to 100 ms.
- **Search less below a function with many callees.** The fast back end decides what to inline by
  searching all that a function reaches. A `main` that calls 24 functions, each of which calls 25 more,
  takes about 170 ms to make again after any edit below it. Done when that takes under 50 ms.
- **A `.dg` edit in under 50 ms.** On a small model `check` and `run` take about 0.1–0.2 s after an edit.
  Unused mailbox, lock-pending, weak-ordering `loc`, and transition `__View` machinery is now omitted from
  generated Rust (14–25% less generated code, ~10–12% faster edit-to-check on `peterson.dg`), leaving `rustc`
  codegen and the linker. Done when an edit-to-check cycle finishes under 50 ms (faster linking or the fast
  back end).

### Superset of Rust and Rattle

- **Infer the type of a name bound to `!` of a literal.** `let m = !255; store x = v & m;` with `x: u64` is
  rejected by `danger check` with "mismatched types (expected `bool`, found integer)", and `danger prove`
  refuses it as a value "whose type is not known"; rustc infers `m: u64`. `x & !255` written in place works
  in both. Done when both take the type from the use, as rustc does.

- **Print the lanes of a vector.** `{:?}` of `core::arch` vectors such as `uint8x16_t` and `__m128i` prints
  only the type's name (`simd_debug` in `library/std/src/fmt/values.rt`), where Rust prints the lanes, as in
  `uint8x8_t(1, 2, ..)`. Done when both print the same text.
- **Every crate builds unchanged.** `crates/dangerc/src/cargo/patches.rs` edits the source of
  listed third-party crates so that they build. Each patch marks a Rust feature Danger lacks. Done
  when that table is empty.
- **Unwinding on every back end (blocked: needs a decision from Jack to change it).** The decision is that
  only LLVM unwinds, and only for a program that asks (`docs/unwinding.md`). The other back ends refuse such
  a program, name the setting that asked, and say to use `--backend llvm`. If the decision changes, the
  Rattle back ends need landing pads and unwind tables, and their proofs a rule for a caught panic. Done when
  `tools/mir-llvm/tests/programs/unwind_*.rs` run alike with each.
- **A panic of the library's core carries its text.** `unwrap()` and `expect(..)` on `None`, an index out
  of range and an overflow unwind with `()` as the payload (`report` in `core/src/panicking.rt`), where
  Rust's is a `&str` or a `String`. Done when `unwind_payloads.rs` covers each, and prints what rustc's build does.
- **Unwind out of a sort.** A `sort_by` whose comparator panics under `catch_unwind` ends the LLVM build in
  `Illegal instruction` (`tools/mir-llvm/tests/programs/unwind_std_sort_by.rs`). Rust catches it.

### Every architecture

- **Report proof limits at the point of use.** `prove --brief` now preserves
  fixed parameter values and arithmetic limits from each restricted certificate.
  Done when a consumer can ask whether two proofs cover the same sizes, arithmetic
  and assumptions before composing them, with a diagnostic for each mismatch.

- **Replay optimization proofs per MIR operation.** Format 2 `.pfacts` now bind
  every optimization fact to the canonical `mir_sha256` digest of each MIR function
  (refusing unbound format-1 external files and stale digests in `mir-llvm`).
  Remaining work: independently replay each derivation at individual MIR operation
  granularity inside the emitter so per-operation atomic weakening can be justified
  without function-level digests.

- **Reuse unchanged runtime objects.** The freestanding LLVM driver builds 31 C objects
  before looking up its executable cache. Four workers cut a local AMD replay of that
  step from 1,641 to 417 ms. Done when repeated builds skip Clang for unchanged runtime
  inputs and invalidate the objects on compiler, flag, target, header or source changes.

- **Select byte reductions per loop.** The verified x86-64-v3 driver cuts the AMD sieve median
  from 91.30 to 87.05 ms in [96 triples](bench/verified-2026-12-29/packed-epyc.csv). A 16-byte
  tail or a separate word reduction makes it repeat the normal pre-link compile. Done when
  both loops get their preferred code in one pass without slowing unrelated kernels.
- **Tune vector loop unrolling across LLVM releases.** LLVM 19's pre-link threshold of 400
  changes only `sieve_matmul` among seven verified x86-64-v3 binaries. A threshold of 1024
  at compile and link time slowed `alias_kernel` from 239 to 798 ms. Done when the same gate
  runs on other supported LLVM versions and targets before any wider rollout.

- **Prove the LLVM projection and argument attributes.** The verdict driver passes optional inline and
  feature sidecars to mir-llvm. Arbitrary MIR projections still cannot take `inbounds` (the
  before-allocation counterexample in `docs/proof-track.md`). Done when an AnTT witness identifies
  eligible projections and disjoint argument storage, and all seven release benchmarks meet
  `rustc -O` with and without a proof kit.
- **Benchmark verified ARM64 release builds.** `scripts/bench-quiet.sh --verified` compares
  seven x86-64-v3 programs on a quiet Linux host, including `generic_dispatch.rs`. Done when
  the same verdict, output and median checks run on native ARM64 with a matching CPU target
  and a measured quiet core set. ARM64 timings not measured here.

- **Bound every recursion of the compiler.** Some passes of the front end recurse once for each level that
  the source nests, so a deep enough source ends the compiler for lack of stack. They are the last lines of
  `compiler/cli/tests/recursion/arm64.txt`, and `library.txt` lacks them. Done when each is a loop or has a
  limit that an error names, and `tools/stack-depth` passes for x86-64 again.
- **Run every test program on the ARM64 back end.** Nothing runs `rattle/rattle/tests` there. Upcasting a trait
  object recurses until the stack ends (`tests/dialect/upcasts`), `TypeId` and `type_name` give a stand-in
  (`dyn_ids`, `type_names`), and `boxed_number`, `objects`, `unions` and `first_programs/bank` do not compile.
  Done when a script compares each program with its `expected.txt` under `qemu-aarch64` and all agree.
- **Install a native aarch64 Rattle.** The toolchain in `~/.danger/toolchain/aarch64-unknown-linux-gnu`
  (0.1.28, git_rev 2ba2d2ab) is an x86-64 static binary that this aarch64 machine runs under qemu. A
  native build from `dev/aarch64-native.sh` (stage 1 and stage 2, about 20 and 33 minutes on 8 cores under
  qemu) was started in a worktree at 48f2ad83c and left with a partial `build/aarch64-seed/tree` (1.7 GB),
  not installed. Done when the native toolchain is installed, the MIR explorer agrees with `--explorer
  local` on the examples, and the time `danger check` saves through it is measured.
- **Toolchains lag main's library.** The released aarch64 toolchain (0.1.28) stops at `#[dst_form]` in
  main's `library/core` — a `danger build --backend llvm/rattle` on a bare box rebuilds the library with
  the toolchain's compiler and fails on the newer attribute. `dev/seed.sh` on x86-64 and `dev/aarch64-native.sh
  --library` on ARM64 build a seed compiler from the toolchain over the toolchain's own library (the seed
  for this took the stage-1 antt build plus the two compile stages). Done when the release flow ships a
  toolchain whose compiler reads the library that the same release's sources ride, or the first LLVM build
  after a checkout names that gap instead of the missing attribute.
- **Finish RISC-V.** `--target riscv64` builds with the LLVM back end and has run only under `qemu`. It has no
  verdict, no unwinding, no foreign code and no stack probes, and nobody has checked its fences against the
  memory model. `docs/new-target.md` has the list. Done when its table has no gap for RISC-V.
- **Wire automatic MIR-symbol expectation extraction and Cargo `--verdict` relink checks into `arm64_validate`.**
  `crates/dangerc/src/arm64_validate.rs` (`danger validate-arm64`) now decodes AArch64 atomics, barriers,
  control flow, stack frames, traps/sysregs, enforces W^X and `LC_MAIN`/`e_entry`, supports per-symbol
  `MirSymbolExpectation` cross-checks (`validate_mir_against_binary`) and structured `--json` verdict digests,
  and is proved by `proofs/src/ArmPostLink.antt`. Cargo `--verdict` builds do not yet extract MIR expectations
  automatically from the compiler or relink twice to verify determinism. Done when Cargo AArch64 `--verdict`
  builds run `validate_mir_against_binary` automatically and embed its verdict digest into `--receipt`.
- **Wire PTX, SPIR-V, and Windows x86-64 target models into `danger check` and codegen.**
  `proofs/src/PtxScopes.antt`, `proofs/src/SpirvMemory.antt`, and `proofs/src/Win64Model.antt` prove the
  scoped GPU memory-ordering and Windows x64 ABI/TSO contracts in AnTT, but `.dg` models cannot yet declare
  PTX/SPIR-V thread scopes (`CTA`/`Workgroup`/`GPU`/`Device`) and the Windows PE32+/x86-64 backend does not
  yet emit a post-link ABI/stack-alignment validator. Done when `danger check` checks scoped GPU models and
  Windows x64 `--verdict` builds validate shadow-space and non-volatile register preservation.
- **Emit NEON instructions for the aarch64 intrinsics.** `library/core/src/arch/aarch64.rt` answers the
  NEON intrinsics that `httparse`, `simd-adler32` and `vsimd` reach for (lane-wise add/sub/compare,
  min/max both by lane and across the vector, saturating add/sub, widen, the pairwise `v*` family,
  `vtbl2`/`vqtbl2` lookups, `vuzp`/`vzip` in their 64- and 128-bit forms, `vld1q_dup`, the `x2`
  pair loads and stores, and the rev/hadd/tst/bsl ones) as bodies over the portable `simd_*`
  operations, which the back end lowers opcode by opcode. `interface` passes with
  `--target aarch64-linux`, and the workspace reach got past `vsimd` once the pair types landed.
  Done when each body maps to its instruction (or a small family), checked by comparing
  `qemu-aarch64` runs of `bench/` and the same program through the LLVM back end.
- **Tell a release build where an intrinsic fell back to its body.** A call of an intrinsic
  whose row names a feature the caller doesn't carry — the aarch64 AES rows need
  `#[target_feature(enable = "aes")]` on the caller — compiles the portable body instead of the
  instruction, twice to ten times the code and no slower proof to show for it. A `danger build
  --release` that counted those at emit could print one line naming the call sites. Done when a
  release build over a model with an unfeatured AES call says so, and none through the row's path.
- **Run the back ends A/B on one box.** `scripts/backends.sh` compares every back end's build of a
  model against rustc's, but only through a remote `DANGER_BUILD_HOST`. The three intrinsics that
  lockzippy and jumpzippy reach for (`vpaddq_u8`, `vaesdq_u8`, `vaesimcq_u8`) landed with a
  differential proof over the ecosystem models built by the rustc and llvm back ends, each checked
  against the portable reference in the same run, plus FIPS-197 C.3. Done when the same script
  runs on an aarch64 host without a build host: it stages its own binaries locally.

### Checker

- **A tuple struct with an array over 32 gets a Default too.** gen.rs now writes `impl Default` with
  `std::array::from_fn` for a named-field struct with an array field, so spec state over 32 words checks
  through its effects (G7; test `a_spec_with_an_array_over_32_words_is_checked_through_its_effect`).
  A tuple struct or a generic one still derives, and fails over 32. Done: the same impl for those.
- **Aux code copies a real local only when it moves it.** Today every hoisted real local an aux block
  names is bound by `.clone()` in the model, so `aux { names = ns; }` compiles and leaves `ns` (test
  `aux_code_that_moves_a_real_local_into_aux_state_compiles_and_leaves_the_local`). A read such as
  `ns.len()` pays the clone too; not measured. Done: clone only a local used by value, borrow the rest.
- **Run the Windows job object.** On Windows `danger` enters a job object that ends its children with it
  (`danger_rt::lifeline`). It compiles for `x86_64-pc-windows-gnu` and has never run. Done when a test
  on Windows kills a `danger` and sees its checker end within a second.
- **Audit models that call their package.** `danger audit` refuses a model that calls code of its package, and
  leaves a break in a `machine` that catches panics undecided. Each broken program is a file, which
  `crates/dangerc/src/audit/written.rs` writes, so it would have to take the model's place in a copy of the
  package. Done when `danger audit examples/mixed_cargo` answers as a check of each broken program does.
- **Agree on `at(..)` behind a lock.** After `lock g = m { b = 2; } label here;` a process stands at `here`, as the
  local checker says and `docs/syntax.md` means. The MIR explorer also judges a moment before it, so it reports
  `p[0].b <= 1 || p[0].at(here)` as broken. Done when it agrees with the reference of
  `crates/dangerc/tests/support/regions.rs` in the comparison of `tests/mir_agrees.rs`.
- **Compare larger models with the MIR explorer.** `crates/dangerc/src/covered.rs` refuses its pass for a
  `struct`, a `machine`, a loop or a closure in a claim, and a weak ordering beside a lock, a mailbox or a
  liveness property. One word with `seqcst` and weaker operations has runs in C++ that the explorer does
  not make. Done when `examples/two_phase_commit.dg` and `examples/termination.dg` pass with `--explorer mir`,
  and 2,000 random programs with all that they contain end without a wrong pass.
- **Refuse a file that a step writes and another reads.** `check/again.rs` takes steps again and compares
  the ends. If `proc p { set(3); .. }` stands before `proc q { let n = count(); .. }` over one file, the
  first sample has written the 3 already, every later read agrees, and the model passes. Done when
  both orders of the two processes are refused, and a program that only writes a log is not.
- **Explore a choice without keeping it.** A process local that holds a `choose(..)` value is part of
  the state until it is overwritten, so a model with several looping actors that each choose first ran
  past 50M states (`retire_at_cover.dg`, first form). Folding every actor into one `world` process with a
  single `choose(0..63)` per step brought the default to 428,659 states. Done when a value chosen and
  read in the same step is not stored, and dead locals are dropped at each step.
- **Reduce partial orders and symmetry in the checker.** Models do it by hand: Lipton movers, zxid
  ranks and dead-word zeroing in `canon` (tmp newengine `env.dg`, `model.dg`), and still newengine
  `model.dg --spec Engine --model merge` (one fault) has 20,182,085 states, 6 to 9 minutes on 4 threads of
  a busy machine; statemin `sm.dg` passes 4M. A spec is one array, and each action ends in `canon`, which
  reads and rewrites all of it, so no analysis of what an action reads and writes can find two that
  commute. Done when a spec can name its normal form apart from its actions (say `normal canon;`), the
  checker relabels with it only to compare states, and stubborn sets over the actions' reads and writes
  bring those models to a minute. `--symmetry` also turns off the threads' invariant checks (`expand_from`).
- **Keep fewer bytes for each state.** A state costs its share of the tree of hash-consed 4-word leaves
  (8 B for a root of two children, 16 B for another node or 32 B for a leaf, and about 6 B of table for a
  node), 4 B to name each root's state, about 2 B to say its root, and 1 to 3 B of the discovery log: the
  progress line says how much of each. three_counters.dg and postgres_group.dg cost 22 and 25 B a state,
  near what a state that shares all but its root must, but paxos.dg costs 45 B: most of its trees have
  4 leaves right under a root of 16 B, and no order of its words was found to be better. Done when paxos.dg
  costs under 30 B.
- **Measure how the explorer scales on a quiet machine.** Every thread expands states and adds them to
  the tree, and one decides each step in order, which takes 0.35 s of paxos's 22 s of work. With a load
  of 12 to 15 on 8 cores, paxos takes 22.0 s on 1 thread and 5.0 on 8. Done when 8 threads are measured
  to run 6x faster than one with nothing else running, or what stops them is known.
- **Tell what a long MIR exploration has run before it ends.** On dz-port's deltazippy.dg
  `danger check --explorer mir` printed nothing for its first 12 minutes (peterson.dg: 130,000 states
  in 5 minutes, and past 12 minutes with no result), and the explorer says nothing on stdout until it
  hands over its report, so `check` names only the elapsed time on stderr every 30 s and the verdict
  comes at the end or at `-- --max-states N` (INCOMPLETE). Done when the explorer streams its own
  state counts, and the bounds it runs under, on a fixed cadence of its own.
- **Spill the tree to disk.** `DANGER_STATE_MEMORY_MB` gives the tree half of its budget. When that is
  spent, or the machine runs short (`memory::has_room_for`: a quarter of it or of the control group must
  stay free), the tree stops growing; the log is then made whole again from the tree, and the search goes
  back to finding states by fingerprints and replaying them from the root, in one thread, which on
  newengine drop went from about 20,000 states a second to under 1,000. Done when the tree spills to disk
  as the log does, and the threads go on reading it.
- **Expand states on every thread without the tree.** The threads only share states that the tree keeps
  (`Explorer::share`), so a model whose state has no fixed word form (`M::rows()` is `None`: a
  `String`, a `BTreeMap`, a generic type or one of a `mod`), `DANGER_STATE_ROWS=0`, or a tree that is
  full, searches in one thread at 100% of a core. Done when a `Send` state read back by the search thread
  is expanded by them too, with the same state numbers.
- **Finish pl.dg's insert scenario.** `--model insert --no-liveness` is past 37M states, at about 90 B a
  state, unfinished. Done when it finishes in minutes on 8 cores, with reduction or a smaller model.
- **Take `--model` after the other options.** Reported: `--model` after `--no-liveness` or `--max-states`
  fails with "unsupported option --model for this input". Not reproduced with this commit's `danger`:
  `check pl.dg --max-states 10 --no-liveness --model pin` runs, as does `--no-liveness --spec Engine
  --model merge0` on newengine `ne.dg`. The same words do come for an option that does not exist
  (`--invariant`, shape-mod `lc/res/pq_safe`), with a hint about Cargo projects that does not fit a `.dg`
  file. Done when a test holds every order of the model options and an unknown one is called unknown.
- **Check liveness of shape-mod pl.dg.** `lc/pl.dg` (the default scenario) with its `settles` claims
  does not finish in 2M states. Done when it finishes in minutes: the liveness benchmark beside the safety ones.
- **Build an optimized audit checker only when it pays.** `danger audit` builds an optimized checker
  beside an unoptimized one that takes longer than 2 s, and starts over once it is there. The build
  costs 7 to 18 s of processor time. Done when an audit starts over only if it ends sooner for it.

- **`--lib` with the llvm back end.** `danger build --lib` links with the rustc back end only. Done when
  `--backend llvm --lib` writes the archive from the MIR the MIR explorer checks, and a content hash
  ties the checked MIR to the linked one.
- **Crashes in the model of a linked runtime.** `STEM_shutdown` and a panicking process end the
  program, but the checker explores no run that crashes and starts again. Done when `restarts N;` lets
  the checker reset processes, shared state and the network at any step, up to N times, while spec
  state that effects bind (the host's) persists.
- **Branch protection without nightly.** A `--lib` archive for aarch64 carries BTI and PAC by building
  the standard library with a nightly `cargo -Zbuild-std` (`crates/dangerc/src/protect.rs`), once a
  compiler, about a minute. Done when it needs no nightly toolchain (a stable `-Zbranch-protection`, or a
  protected std that Danger ships), and when the llvm back end sets `branch-target-enforcement` too.
- **Narrow a choice by a bound on another choice's expression.** A choice is fixed by `c == EXPR`,
  cut by `c < EXPR`-style bounds, or a union of these under a `||` (`parser/effects.rs` `pinned`);
  anything else is looped over its domain. Done when a bound on an expression of the choice
  (`c + 1 < hi`, `c / 2 == h`) and a `!=` that leaves a small domain narrow it too, and when a range
  domain of a non-integer type (`char`) is cut by bounds.
- **Effects of richer types.** An effect's arguments and result are integers, bools, arrays and tuples
  (the C ABI the host links). Done when a `String`, struct or `Result` crosses it, in the same wire form
  as `STEM_post`.
- **A reply to the host.** `STEM_post` sends to a process; nothing returns. Done when a
  `STEM_call(pid, msg, len, &reply)` blocks until the process replies, and returns -3 at once and
  wakes every blocked caller on a cancel.
- **Seal `--lib` archives on every platform, and see every export.** `danger build --lib` makes every
  symbol but the Danger C ABI local (`crates/dangerc/src/staticlib.rs`, `tests/lib_symbols.rs`), for
  ELF only: on macOS and Windows it refuses. Done when Mach-O seals with `ld -r
  -exported_symbols_list` and COFF with an equivalent, each tested by a host that links two libraries.
  Also: the exports are read from the native source, so a `#[no_mangle]` item that a macro expands to
  is not exported (take them from rustc instead, as `cdylib` does), and the export list could be
  written beside the archive, with a C header of the `STEM_*` entries, for a host's build to check.

### Prover

- **Prove pointer attributes at each lowering site.** A verified Rust contract can now
  emit a fresh file with `danger check FILE.rs --prove --output NEW.rs`. LLVM still needs
  allocation and disjointness evidence before attaching `inbounds` to projections or
  `noalias` to indirect arguments. Done when the before-allocation case in
  [the proof track](docs/proof-track.md) keeps defined behavior and positive controls
  produce the justified attributes.

- **Infer symbolic offsets between counters.** [The induction guide](docs/formal-induction.md#inferring-loop-invariants-in-function-contracts)
  shows how `danger prove double.rs` handles `j` starting at one. Done when
  `j` can start at a parameter `bias` and prove `result == 2 * n + bias` under
  `n <= (u64::MAX - bias) / 2` without a manual invariant.

- **Extend [Cargo contracts](docs/formal-induction.md#rust-contracts-in-a-cargo-workspace) to imports.**
  Path-only workspaces now support proof, audit and a checked `build --release --contracts`.
  Done when renamed imports, selected features, receivers and mixed Rust/model packages
  preserve the same proof identities and a change to the callee invalidates every caller.

- **Track the scope of every Rust pattern.** The tuple closure in
  `examples/epoch_reclamation.dg` now binds `slot` through its argument only.
  Done when nested closures and destructuring in every raw Rust expression agree with rustc.

- **Linearize repeated calls.** `examples/linear_queue.dg` selects internal labels, binds
  a process index to a sequential action and checks result slots. Each instance represents
  one call. Done when a client can reuse a checked sequential interface over many calls per
  process with separately recorded input arguments and responses.

- **Use verified trait summaries at call sites.** The [trait checks](docs/formal-induction.md#trait-contracts)
  in `danger check tick.rs --prove` cover `&self` and `&mut self` on local scalar
  records. Done when a generic caller can rely on the summary of a default or
  implemented method across modules, including its receiver updates.

- **Auto-split on an action's parameters, not only state words (Track C, 2026-12-29).** newengine's TombRef
  (`action call(h in 0..64, k in 0..65, f in 0..3, m in 0..3)`, state only `bad`) at the production shape ends
  "z3 gave up ... across 1 step: `call`" after 1141 s with `--cases` (1 case, 848,328 terms, 8 jobs, work 16e9):
  the auto-split looks only at state words, and there are none. Moving the parameters into state words set by a
  `pick` action and writing `split on ph in 0..64 | _, pf in 0..3 | _` proves it in 7 s (261 cases, 520 terms at
  most). Done when the split considers an action's parameters (with their domains) like state words.
- **Prove writes to borrowed slices.** The [release pass](docs/cli.md)
  checks guarded reads against the actual length of a shared slice. Extend
  verification to a single write through `&mut [u8]`, showing the length is
  preserved and all other elements retain their entry values.
- **Read a long output array at a symbolic index.** A claim that reads `out[J]` of a `[u64; 529]` step
  result for a param `J` ends in z3 "gave up" (SharedMergeTree step functions), so the claim is unrolled
  over literal `j` by hand. Every literal index proves since `BIT_BLAST` expands selects of stores. Done
  when the symbolic read proves as fast as the unrolled claims.
- **Kill mutants of a step function in seconds.** A downstream mutation run takes about 19 s per mutant
  per job, and one step-function module has about 5,000 mutants: hours per module. Reuse one z3 context
  across mutants (`push`/`pop` of the changed step only), and skip mutants of code outside every claim's
  cone of influence. Not measured here. Done when such a module mutates in minutes.
- **Prove built-in claims of a large model.** Each of the 47 claims of `retire_at_cover.dg` proves in
  20-130 s with `danger prove --only CLAIM --assume LEMMA..` (the lemmas that its group needs, each
  proved by a run of its own), but `--only overflow` with all 47 assumed still ends "the search for
  helper facts spent its work limit", after 775 s and 1.2 GB, so every proof stays "up to the first
  integer overflow". Done when the built-ins of such a model are proved from the declared lemmas, or
  prove with their own budget.
- **Infer parameterized reservation widths.** In [the reservation example](docs/formal-induction.md#spacing-between-concurrent-reservations)
  `danger prove reservations.dg` can guess a spacing of two from observed starts.
  Done when a symbolic width `K` can replace two in the allocation and separation
  claim, and the same proof covers every positive `K` up to overflow.
- **Prove a big step.** One `aux` block with all of the actions of a model made z3 give up; the same
  actions each behind its own `load` (one step each) prove. Done when a step's query is split by its
  branches before it goes to z3.
- **Keep subtracting ghosts linear.** `mops + owe <= credit` with `owe -= 9` at a step where
  `owe == 9 * (pend + pin) + intents` is a lemma made z3 give up; with increment-only ghosts
  (`owed += 19`, `repaid += 9`) `mops + owed <= credit + repaid` proves alone. Done when an
  unsigned subtraction guarded by a lemma's lower bound proves like the addition it replaces.
- **Check a saved proof about messages in seconds.** A check from an empty cache takes 9 CPU-seconds for
  `examples/two_phase_commit.dg`, 22 for `examples/termination.dg` and 55 for `examples/paxos.dg` (6, 8 and 17 s on
  a busy machine of 8 cores). The file now names what each costly question needs (`saved/trail.rs`). What is left are
  the questions themselves, tries of `ask.rs` that give up before the one that answers, and in `paxos.dg`
  a tenth on where it may panic, which its file could say.
  Done when uncached `--check` finishes in seconds and only encodes touched messages.
- **Show overflows that need billions of steps beside weak orderings.** The engine follows one process
  that repeats a loop, or several that take turns (`infer/pump.rs`). A weak ordering or a mailbox leaves
  `overflow` unproved. So does a turn that depends on more than who can step, and a round of over 100 steps.
- **Unroll a loop from a stop inside it.** A `for` over literals whose body pauses in one branch now
  proves, since the variable stays in its range wherever the loop pauses. The same loop written
  `loop { if i == 9 { store y = 1; } if i == 127 { break; } i += 1; }` is still refused as "a loop
  that can repeat without an interleaving point": after the `store` the proof no longer knows that
  `i` is 9. A function that loops up to a param without a limit is refused too.
  Done when both prove, or a fact about the loop does.
- **Prove what depends on the order of messages of one kind.** A proof keeps the order of two kinds of
  message from one sender, and lets two of one kind overtake each other. After `send Msg::Data { n: 1 };
  send Msg::Data { n: 2 }` to a default mailbox, `check` settles that 2 is not received first, and
  `--prove` does not. Done when a receiver of numbered messages is proved to see the numbers rise.
- **Name a predicate over processes.** The lemmas of `paxos.dg` repeat `proposer[p].at("..") || ..` for the same
  three places, since a `fn` cannot read a process. Done when a claim can name such a predicate once and
  use it at any `p`.
- **Write `by` for the user.** `danger prove` finds which hypotheses each step used, and a long proof still
  needs its `by` lists by hand. Done when a proof that ends without them prints the lists that make it fast,
  and one that runs out of work names the lemmas that its last counterexample contradicts.
- **Prove the built-in claims of `paxos.dg`.** `votes.iter().filter(..).count()` in `chosen_by` is read only in
  part, so `panic`, `overflow` and `deadlock` stay open there. Done when they prove from the lemmas.
- **Prove large models in seconds.** From an empty cache, `prove --fresh` takes 130 CPU-seconds for
  `paxos.dg`, 110 for `termination.dg`, 85 for `two_phase_commit.dg`, 44 for `gzippy_ring.dg` and 20 for
  `mpmc_queue.dg`, and `prove --check` 55, 21, 0.7, 9 and 10. About two thirds of it is z3 and most of the rest
  the built-in solver, half of which goes to making the clauses of a question. To measure this, give each run a new `DANGER_SHARED_DIR` and `DANGER_TARGET_DIR` and a new
  folder for the program. Most of what is left goes to attempts that spend their whole limit, and to asking which facts
  each step rests on once a proof is found (`saved/reduce.rs`). A repeated recheck takes 0.01 CPU-seconds
  for `gzippy_ring.dg`, 0.1 for `mpmc_queue.dg` and 3 for `termination.dg` and `two_phase_commit.dg`: each
  attempt builds the model and reads every claim at every step again, though z3 is not asked. With
  panic and deadlock proved too, that takes 17 for `two_phase_commit.dg`, over half of it under
  `Eval::messages`. An unchanged `prove` is answered in milliseconds. Tried
  without gain: ending a step at the first guess it refutes; asking the built-in solver
  for a verdict and a core at once; and sparing z3 the kept questions that it answers again
  before a new one (under 1% of the wait). Asking z3 for a core
  first without mailboxes finds the proof of `mpmc_queue.dg` a fifth to a third sooner, but it repeats
  facts between claims, and each recheck from scratch then takes a twentieth longer. Done when finding takes under 10 s and
  checking under 1 s on an idle machine.
- **Account for repeated solver work in directed search.** The search can reuse
  a checked local refutation and still ask Z3 to choose counterexamples. Done
  when a trace reports time and work units separately for local hits, misses
  and the remaining Z3 calls, including unsatisfiable cores.
- **One solver for every mutant.** `audit --mutate` proves each mutant afresh: new z3 processes, the
  whole script sent again, though only one function changed. Not measured. Done when mutants share one
  session with `push`/`pop` and the terms of everything the change does not reach.
- **Turn a credit equation into a spending bound.** The reached-state miner in
  `formal/control/infer/measured.rs` now tries `C * counter` at several prices and recovers
  `ios + C * buffered == acked + C * acked` on sampled rows. Done when the prover derives
  `ios <= (C + 1) * acked` without a manual lemma and proves that the credit calculation
  cannot wrap. Full explorer-state import and unbounded costs remain open.
- **Count in `aux` without a limit.** A budget over `aux` counters of `usize` is proved up to the first
  overflow of a counter that no build keeps. Done when an `aux` counter can be a number of any size, so that
  such a claim has no limit.
- **Prove more bounds on steps.** `danger prove` settles `P leads_to Q within K` for single processes and
  small sets that share memory (`formal/control/response.rs`). Of random programs with a bound it proves about
  a third (`tests/soundness.rs`): long loops beside locks run out of work, since each combination of
  places gets its own guesses. Mailboxes, weak reads and sets of any size are declined. Done when `K` may grow
  with a `param`, such as `within 3 * N`.
- **Prove liveness of `termination.dg`, `gzippy_ring.dg`, and `mpmc_queue.dg`.** `eventual.rs` now
  propagates `!Q` and stable `P` into waiting states, instantiates non-empty symbolic process sets in
  `helped()`, prioritizes boolean/literal atoms within `PAIRED`, and `response::eventually` keeps normal
  step boundaries with a scaled meter and process-pin turn. Remaining gaps: `termination.dg` (`detected`)
  triggers at `start` before `active = true`, where `mail.rs`'s bag abstraction lets `Msg::Token` starve
  `Msg::Work`; `gzippy_ring.dg` (`writer_finishes`) and `mpmc_queue.dg` (`consumer_finishes`) need
  FIFO/slot-ownership witness instantiation without `STATES` truncation. Done when all three prove.
- **Prove a spec whose action runs a whole protocol step.** A spec over the SharedMergeTree world
  (`[u64; 1320]`, PartLifecycleS6 of `lc/ind/pi.dg`) has an action `world = turn(world, s)`, which
  runs six step functions. With the world symbolic, one step built 5.1M terms in 6-11 s, 4.9M of them
  in the `for k in 0..WORLD` copy that reads through every store of the step. `split on` the slot's
  status, procedure, part and replica makes the words that the step reads literal, so a case builds
  79K terms in 3 s. But the spec then has 4747 cases. On a busy box with two jobs they go at 2-16 a
  minute, and a case with a counterexample takes 30-85 s of minimization on top of that, so round 1
  takes hours. Done when such a round finishes in minutes, for example by building one step for
  all values of a split and asking the solver once per case.
- **Find the run behind a deep counterexample to induction.** A variant with a bug many steps from
  the start ends "not inductive" in a proof by cases, which never searches for runs, and in the
  general engine whenever its random walks (240 steps, 24 rounds, words picked from 0..4) miss it:
  `proof_objects.dg --variant no_session_sync` gives counterexamples to `safe` but no run, and
  `danger check --spec ObjectLife --variant no_session_sync` did not finish in 900 s. A shallow one
  is found: a 4-step bug in a 2-word spec comes back as "a run reaches a state that violates it". The
  explorer does not judge lemmas, so `check --only` cannot settle a broken lemma. Done when a broken
  claim of a spec comes with a run where one exists within, say, 30 steps: a bounded unrolling from
  the start states in z3, or walks that the counterexample's words steer.
- **Prove a spec's built-in claims.** In `proof_objects.dg` (spec ObjectLife), `--only panic`,
  `--only overflow` and `--only deadlock` with all 18 of its claims assumed still end "the search for
  helper facts spent its work limit", after 6-17 s and 22 MB, and they name no site that stays
  open. Done when a spec's built-ins prove from its lemmas, or the report names the step and the
  site that are left.
- **Ablate `requires` preconditions.** `--receipt FILE` emits
  tamper-evident `danger-proof-receipt/v1` JSON receipts across `check`, `test`, `audit`, and `prove`
  (`crates/dangerc/src/cli/receipt.rs`), with an in-crate `verify_receipt` helper; `danger audit`
  ablates top-level and `spec`-scoped `lemma`s, and `--protect-specs` accepts Z3-proved semantic
  strengthenings (`new => old`). Done when `danger audit` also ablates `requires` preconditions, and `--protect-specs` handles bitwise
  and array predicates in semantic strengthening.
- **Honor `DANGER_Z3` in `prove --spec --cases`.** With z3 only at `DANGER_Z3`, not on PATH,
  `danger prove examples/linear_counter.dg --spec Counter --cases` says `cannot run z3` (exit 4);
  `formal::z3::command()` falls back to the plain `z3` on PATH when the run never resolved one.
  Done when every prover path resolves z3 through `formal/z3.rs`. Related: one query's `:rlimit`
  is capped at z3's `u32::MAX`, so a rung above 4.29G units runs at the cap (`solver::sent`); not
  measured whether any query needs more.

### Prover reads more of the .rs/Cargo-like shapes ecosystems need (dz-port, 2026-12-29)

`danger check` settles all seven dz-port .dg ports (dz-port STATUS.md records check PASS for
bzippy2, deltazippy, jumpzippy, lazippy, lockzippy, ppmd7 and xzippy), but `danger prove` reads
none of them: each is refused (exit 3) or left `not proved` (deltazippy) by the prover's front end,
naming the shape it could not read. The four shapes below carry the refusal text this Danger
(2812a8c3f) prints on them, re-measured here per shape. Done when `danger prove` answers
every one of the seven files as `danger check` does, or reads past the named shape with a `stuck`
step and a `next`.

- **`Vec::with_capacity(..)`** and every growth shape after it (`vec!`, `push`, `extend_from_slice`,
  `resize`, `truncate`): refusal `the call \`Vec::with_capacity(..)\`` (lockzippy.dg:40,
  lazippy.dg:4863, ppmd7.dg:1784), `the macro \`vec!\`` (bzippy2.dg:762), and three `not proved`
  claims at deltazippy.dg:165 that all ride it.
- **A struct constructor call** that allocates a field (`BitWriter::new(cap)` at bzippy2.dg:760 makes
  `out: vec![0u8; cap.max(64)]`): the refusal lands on the constructor's `vec!`, so no encode-side
  proof of bzippy2 can start. A constructor of plain fields proves today.
- **A string literal as pin-table data:** refusal `a string here` (jumpzippy.dg:783; deltazippy.dg's
  fresh-oracle hex pins are written the same way).
- **A const-name read of a `const` that is an array:** refusal `the name \`DIST_SPECIAL_END\``
  (xzippy.dg:6279; the same tables live at lazippy.dg:1587 and are read at lazippy.dg:1978).

### Records and lints

- **`use` as a module system: `pub`, `use m::X as Y`, and one copy per program.** `use` now imports
  params, variants, specs, records, codes and shapes, finds modules in folders above, and renames
  a clashing constant to `m__NAME` (docs/syntax.md, tests/use_imports.rs). But it is still textual.
  Every item is visible, two importers of one module get two copies of it, `as` is refused, and a
  spec that two models use is checked again in each. Done when `pub` marks a file's API, and a
  `use` of a private item that another item needs is a warning.
- **Drop a record's range check where the prover settles `panic`.** `inc_pack` and `inc_set_n`
  compare each value with its field in every build, a branch that `--release` keeps, so that a field
  never wraps. Done when a native build leaves out the checks of a program whose `panic` is proved,
  as it does for overflow checks with a checked proof.
- **Nest a record in a field, and match on codes.** A slot's `aux: u24` holds a sub-layout (a 16-bit
  version and a flag at bit 16) that is still decoded by hand. `status: u3 of Rs` now holds only
  codes of a `codes` family, but a `match` on it is not checked to cover them. Done when `aux: Aux`
  packs a record of 24 bits, and a `match` over a field of codes names every code or says `_`.
- **Ask the guards of more claims.** `danger check` reports an invariant `!G || C` whose guard no
  state reached (`UNTRIGGERED`), and a `leads_to` whose left side none did. A `transition`, a
  `forall` over processes (`forall p in w { !p.done() || .. }`) and the MIR explorer are not asked.
  Done when each is, and `danger prove` says when a proved claim's guard is unsatisfiable.
- **Run variant gates side by side.** `check --gates` runs one gate after another; newengine has 55
  variants, each a separate checker run of minutes. Done when gates share one checker build and run
  on `DANGER_JOBS` lanes, with the memory of each capped.
- **Lint what a status means.** `danger lint` finds a bound written at the model's size, but not an
  insert that reads every failed status as "the node is absent" (`!= RS_OK` where `== RS_NONODE` is
  meant), because no declaration says which values a status has. Done when a status is a typed enum
  field of a record (see above) and the lint reports a comparison that folds an error into another
  value.
- **Tell a shape from a coincidence.** The lint matches a literal against every shape of the same
  model size, so with `NH = CMAX = AMAX = 2` each `< 2` names all three, and sizes of 64 and up are
  left out because they read as word widths. Done when a model can mark which shape bounds an
  array (`[u64; NX]` read with a literal index) and the lint follows types, not values.
- **Run coverage jobs side by side.** `danger coverage --jobs` checks one model after another. Done
  when jobs run on `DANGER_JOBS` lanes under a memory cap, as `ck.sh` lanes do, and a job can be
  given its own `--max-states`.
- **Cover goals of the prover and the MIR explorer.** `cover` goals are asked by the explorer of
  `danger check`; the MIR explorer and `danger audit` do not ask them, and `danger prove` cannot say
  that a goal is unreachable. Done when each answers for goals as it does for claims.
- **Say gave up and work limit apart without reading reasons.** `--verdict` tells `gave_up` from
  `work_limit` by danger's own words in the reasons of open claims, and a proof that spent its work
  before it found helper facts still exits 3 without it. Done when the prover keeps a typed cause
  with each open claim and the JSON carries it, and `--verdict` reads only that.
- **Fresh handles without naming each place.** `fresh Key: u64 in objs, snap except 0;` and
  `fresh!(Key, v)` check a new handle against the places the pool names, in a spec or a program's
  plain variables. The places are the author's to list: one left out (a snapshot) hides the bug. Done
  when a pool can be a type, `Handle<Key>`, that the checker finds in every variable and message of
  the state on its own, and a `shared` atomic can be a place, read without a `load`.
- **ABI enums from constant families.** A program whose ids are plain constants (`PROC_INSERT`,
  `K_READ`, ..) gets them as constants in the ABI header, not as an `enum class` with a `_name`:
  only a `codes` family is one. Done when the author can say which prefixes are families without
  rewriting each as `codes`, or a lint names the families that should be.
- **Partial and failing storage flushes.** `examples/redo_log.dg` checks interrupted recovery
  between `step` blocks across bounded crash epochs. Each `fsync();` still succeeds and flushes
  all words. Done when the model can expose a failed flush and separately flush data and metadata.
- **Network disciplines for mailboxes.** `examples/gst_link.dg` and `examples/byzantine_multicast.dg`
  share guards for partial synchrony and a bounded set of corrupt identities. Done when a mailbox
  declaration can generate the pending packets, deadlines and authenticated delivery actions across
  multiple rounds, with the same traces in simulation and exhaustive checking.
- **Shrink nondeterministic choices.** `danger sim --seeds COUNT` finds the first sampled
  failure, records the seed and reduces the schedule. `--fault STEP:ACTION=INDICES` can pin
  choices. Done when the shrinker can simplify payloads and choices as well as delete steps,
  while replaying every candidate against the same failed claim.
- **A fault adversary library.** Done when a fault mode (a lost reply, a late apply with N pending
  slots, a partial S3 DeleteObjects, a session lost mid-step) is declared once and the checker
  builds its queue, where an env now hand-rolls one late slot in fixed words.
- **Replay traces of every type.** `danger replay` reads integers, bools, arrays, `Vec`, `Option` and
  tuples from a trace. Done when a spec variable or a parameter of a struct or enum type of the
  program can be read and compared too (a derived reader for each type), and the abstraction from
  concrete state to the model's words, now the adapter's own code, can be written in the .dg file.
- **Record a replay.** Done when `danger replay --write` fills in each `result` and `after` that a
  trace leaves out with what the model gives, so an adapter can start from a golden trace.
- **Help when z3 gives up.** Done when a claim that z3 gave up on comes with the state that breaks
  induction, candidate lemmas, or an automatic split by case. A proof by cases (`--cases`, `split on`) now
  splits a case that z3 gives up on by itself; the general engine (`danger prove` of processes, or of a spec
  without `--cases`) does not yet.
- **Resumable and distributed checking.** Done when the state store can spill to more disk or to S3
  and a search resumes after a stop, so that one-fault models are not capped by local disk, and,
  later, when a search can be sharded across machines.
- **Shape-parametric proofs.** Done when a loop claim is proved for every N (by symmetry or by
  induction over the shape), so that the production shape is no separate splice.
- **Key gates by the semantic digest.** `danger digest` and the stamps of `emit` carry a digest of
  the tokens that comments do not change. Done when `danger test`, `--gates` and `--verdict` print
  it with each answer, so that a gate's result can be kept across a comment-only edit by danger
  itself, not by a script.
- **Help when z3 gives up on a large total step (Track C, 2026-12-29).** `prove --spec Total --cases` at the
  newengine production shape (SL 95, OW 397) reported "z3 gave up on `overflow` across call(2), call(20)", with
  2.7M terms in one case, and "next: add a lemma that rules out each counterexample's state". A case that z3
  gives up on is now split by itself, on the words its branches test (st[0], then inp[0]), and the prover names
  the `split on W in D | _` hint that does the same. Still open: the `next` says "add a lemma" where there is no
  counterexample, and the prover does not say which sub-term (the loop or the call) is too large. Done when a
  give-up says "too large, not refuted" with its largest sub-term. A split rebuilds every cell's step from the
  source: building the step once for all values of a split word and asking the solver once per cell would be
  faster (see "Prove a spec whose action runs a whole protocol step").
- **Spill-to-disk without a hard stop (Track C, 2026-12-29).** `check` with DANGER_STATE_DISK_MB stops at the cap
  ("INCOMPLETE, 27,262,976 states", tdrop_data) and loses the run. Done when a run can be resumed from its spill
  on a larger box, or the cap pauses rather than ends (see "resumable checking").
- **A fault adversary with more than one pending late multi (Track C, 2026-12-29).** newengine env.dg keeps one
  late-multi record (words 147..171); a second lost multi overwrites the first, so FAULTS = 2 models cannot hold
  two pending late copies (review B4). Hand-rolled per model. Done when a fault library gives a bounded queue of
  pending effects with canonical order, so models stop re-implementing it.
- **Stamp the input's and the binary's sha256 in every verdict (Track C, 2026-12-29).** newengine's ck.sh and
  reprove.sh now compute sha256 of the input and check DANGER_SHA256 themselves (gate_env.sh, temporary). Done when
  `check` and `prove` print `input sha256` and `danger sha256` in the verdict (and in --verdict JSON) and refuse a
  `--expect-sha` mismatch.
- **Fresh-handle types (Track C, 2026-12-29).** The handle-reuse class has been hit three times in newengine (S3
  keys, cover's result handle bound to a snapshot object, gc_collect's literal tombstone handle 7). Done when a
  step function can declare a parameter as a fresh handle and the prover checks that it is never compared equal
  to, or written over, a handle bound in the step's inputs.
- **Lint: a masked accumulator in a state word (Track C, 2026-12-29).** `danger lint` (50a6) passed newengine
  protocol_k10fix5r2.dg's `s[6] = (st[6] & 255) + (popc8(hid) & 255)`: a count carried across steps in a state word
  and masked to 8 bits, which wraps at production once more than 255 parts are hidden (a real bug: the marker went
  while hidden parts remained on other pages). The loop-based literal-cap check does not see it, because the count
  grows across calls, not within one loop. Done when lint flags a state word (or any value returned and passed back
  in) that is incremented and masked or wrapped by a literal below its production range.
- **Lint: a literal handle equal to a shape (Track C, 2026-12-29).** The same lint passed gc_collect's
  `ne_put(o, n, CREATE TOMBSTONE, 7, ...)`: a literal 7 = NX - 1 used as a *value* (a handle), not as a bound. It is
  a model-reserved position that is a real part handle at NX = 64. Done when lint reports a literal equal to a
  shape, or a shape - 1, passed as an argument or stored, not only literals that bound a range or a comparison.
- **Lint: mark a file or a function as model-only (Track C, 2026-12-29).** On the full newengine module, 84 of 90
  findings are in the model's own environment (env.dg, model.dg), whose world layout is fixed at the model shape by
  design. Done when `shape` declarations can scope the lint to the shipped functions (for example `--only
  protocol.dg`, or an attribute on the env functions), so that the shipped part is not lost in the harness's noise.

## Per-claim slice digest: finer than a name (newengine Track C, 2026-12-29)
- **Shipped.** `danger digest FILE --claim C | --claims [--spec S] [--model M] [--variant V..] [--prove] [-- OPTS]`
  (docs/cli.md, Digests). The slice is the closure by name of the claim, the spec's init and actions, the model's
  constraints and bound params, and the variants.
- **More powerful.** A spec whose actions dispatch on a state word (newengine's `step_of(proc, ..)`) reaches every
  step function from every action, so a protocol edit re-runs every model-check result. Two refinements would cut
  that, both needing a sound value analysis rather than names:
  - fold the bound params (`SCEN == 12`) and the variants, and drop the branches they rule out;
  - bound the values a dispatch word can take from the literals the reachable code stores in it (`begin(w, s, 21, ..)`),
    and keep only the arms of `step_of` they select.
- **Shipped too:** a slice by what ran (`danger check --record-calls SIDECAR`, `danger digest --carry SIDECAR`).
- **Still to do.** `--prove` has only the static slice: the prover would have to record which definitions its
  encoding read. A program with processes is not cut (its front end reads functions to lay out the steps).

### Proof lockfile, bisect & adversarial contract audit

- **Carry all SMT obligations through a dependency build.** `danger certificate` checks
  multiple independent Boolean Rust postconditions per file. [Certified Cargo builds](docs/cli.md#replay-a-rust-dependency-contract-without-an-smt-solver)
  replay them without a solver and keep distinct artifacts per source snapshot.
  `danger lock --embed` includes the Alethe certificates for downstream builds
  that receive no sidecars. Done when `prove`
  exports its actual bitvector and array obligations, each dependency replays a complete
  proof against regenerated queries, and missing or unsupported steps prevent a pass.

- **Verify proofs on `danger lock --verify`.** `danger lock` pins file and `.proof` SHA-256 digests, solver
  version, AnTT cleanliness, and claim counts in `danger.lock.json` (`danger-proof-lock/v1`), and
  `danger lock --check` verifies digests without re-running Z3. Done when `danger lock --verify` also re-checks
  every pinned `.proof` file with `danger prove --check` in parallel.
- **Multi-file `use` extraction in `danger bisect`.** `danger bisect <good-ref> <file.dg>` extracts the target
  model and its companion `.proof` file via `git show <sha>:<rel-path>` without touching the working tree, but
  does not yet extract sibling modules imported via `use`. Done when `bisect` transitively extracts `use`-imported
  files from each commit into the temporary directory.
- **Richer adversarial cheat synthesis templates.** `danger audit` (`crates/dangerc/src/audit/cheat.rs`) tests
  constant (`0`, `1`, `-1`, `false`, `true`, `None`) and identity-parameter return cheats against
  `#[requires] => #[ensures]` in Z3. Done when it also synthesizes boundary cheats (`u*::MAX`, `i*::MIN`,
  `min`/`max` of two parameters, and `Some(0)`/`Ok(0)` for `Option`/`Result` return types) and struct-default
  cheats.

### Spec parameter domains too wide to list

- **Refuse before the search, and stop suggesting `check`.** `danger check` refuses a spec action whose
  parameter ranges over more than `danger_rt::check::MOST_DOMAIN_VALUES` (2^20) values, but only when a step
  first lists the domain, at run time. Done when `danger check` names such a domain (a constant one, after
  `param`s and `const`s) before it builds the checker, and the `danger check` that `danger prove` suggests for
  a CTI (`formal/control/saved/command.rs`, `check_line`) is left out for such a spec.
