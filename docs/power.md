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
| Conservative | **No.** Only for the Rust dialect Rattle reads | Programs that need unwinding, `union`, `repr(packed)`, `repr(C)` on enums, `asm!`, `core::arch`, procedural macros or build scripts do not compile. Each is a row in the ledger in [syntax-v3.md](syntax-v3.md); unwinding is designed in [unwinding.md](unwinding.md). |
| No guarantee lost | **Yes for release builds on x86-64**, which carry a verdict, with Rattle's own back ends or LLVM. Not for rustc, AArch64 (see "AArch64 verdicts") or `--unproved` builds | Ownership, borrowing, lifetimes, `Send` and `Sync` are checked, and Rattle's borrow checker accepts conditional-return borrows rustc's NLL refuses (Rattle's GUIDE, "Borrow checking"). An unproved Rattle build has known type-checker holes through which safe code can make a borrow `'static`, pass any type as `Copy` or `Send`, or index without a bounds check (Rattle's `docs/THREAT_MODEL_DETAILS.md`, "Safe code can corrupt memory in an unproved build"). A verdict rules those out. `danger build --release` with `rattle`, `rattle-o3` or `llvm` proves the emitted program, runtime included, safe with the trusted compiler against a standard library that Bazel proved without debug assertions, or fails. Rattle's back ends ship the executable the verdict compiles; LLVM compiles the whole-program MIR the verdict wrote, checked by its SHA-256, and fails rather than stub a function it can't compile. All six examples and all 14 variants get verdicts, in 3 to 9 s each, and so do `bench/word_frequency.rs`, `bench/generic_dispatch.rs`, `bench/alias_kernel.rs` and `bench/mpmc_handwritten.rs`; a read out of bounds through a raw pointer gets none. Proving costs the release binary nothing measured: on `mpmc_queue`, Rattle O3 ran in 501.2 ms with a verdict against 535.8 ms for `rustc -O`, and LLVM ran `alias_kernel` in 308.8 ms with a verdict against 309.6 ms without, and `mpmc_handwritten` in 536.0 against 533.6 ms. An LLVM verdict trusts more than a Rattle one: mir-llvm's lowering, `runtime.c`, compiler-rt, clang-19 and lld, and the `noalias`, `readonly` and `dereferenceable` facts it takes from `.references` files that the trusted compiler writes but no proof checks, which also assume the program and library obey Tree Borrows, which MIR's semantics doesn't state ([proof-track.md](proof-track.md) plans the proofs that remove these assumptions). Not covered either way: AnTT's own trust base, which the threat model lists. The library's arithmetic wraps on overflow in a release build as rustc's does (`scripts/release-wrap.sh`). A verdict says only that the program is safe: it may still panic or loop. rustc has open soundness holes of its own and no verdict to close them. |
| Strictly more | Yes | See "The separation". Rust can state none of these properties in the language. Its ecosystem has loom and Miri, which explore or check executions of test harnesses. Danger checks the program's own stated invariants, temporal properties and refinements over sequentially consistent executions, and refuses a program whose weak orderings could make that unsound. |
| No speed lost | Mostly, through the LLVM release build | Release builds wrap on overflow as `rustc -O`'s do, and the LLVM path emits Rust's `noalias` (the price: `unsafe` code must obey Tree Borrows). On a quiet host, the LLVM release build is as fast as `rustc -O` or faster on six of seven benchmarks: 307 against 412 ms on `alias_kernel`, 129 against 160 on `word_frequency`, 375 against 400 on `collatz`, and level on `sieve_matmul` and the contended queue. It is behind on `generic_dispatch`, 403 against 324 ms, until a lemma about `split_first_mut` lets it emit `inbounds` on the slice iterator's step. The numbers and causes are in [llvm-backend.md](llvm-backend.md). On AArch64, Rust's `Relaxed` costs an acquire load (`ldar` or `ldapr`) and a release store (`stlr`) where rustc emits a plain `ldr` and `str`, and acquire-release read-modify-writes, until Rattle's machine gains a relaxed mode. A bare `ldr` is unsound against the machine, which forbids load buffering (`Relaxed.antt`), and so is a bare `str`, which lets a reader see stale data after a flag (`Views.antt`); herd7 checks both. The relaxed store's `str` is written (the fork's `wip/mir-llvm-speed`, `mir-llvm --machine weak`, with `tests/weak_stores.sh`) and ships when four things land: the `Weak` machine in `logic/semantics/machine` with core's `relaxed_` functions (`wip/weak`), adequacy over `Weak` (M3), the mapping of `str` stores and `ldapr` loads onto `Weak` (proof-track.md), and a verdict that records its machine, which `--verified` needs before it takes `--machine weak`. Loads stay `ldar` or `ldapr` and read-modify-writes keep acquire. x86-64 pays nothing. The cost has not been measured on hardware ([llvm-backend.md](llvm-backend.md)). |

## AArch64 verdicts

`danger build --verdict --target aarch64` is refused (`crates/dangerc/src/backend.rs`), and stays refused. A verdict proves the
whole-program MIR safe against a host, and mir-llvm compiles that MIR for AArch64 unchanged. So the
question is whether AArch64 Linux is a model of that host. The host is `linux_host` in the fork's
`logic/linux/host/src/Host.antt`: `target = x86_64`, and `system_calls = linux_calls`, the x86-64
table in `logic/linux/calls/src/Rows.antt`. It is not a model of AArch64, because of the table.
Paths below are in the fork under `rattle/`.

| Where the target could matter | On AArch64 | Holds? |
|---|---|---|
| Layout | mir-llvm's `layout.rs` ports Rattle's algorithm and reads no target. The `Target` fields that layout uses (`third_party/minirust/logic/semantics/language/src/Target.antt`) are 8-byte pointers aligned to 8, integers aligned to at most 16, and little-endian. AArch64 Linux has the same values. | Yes |
| Pointer size | 64 bits on both. | Yes |
| Page size | `Target.page_size` is 4096, and the rules for unmapping and remapping use it (`logic/contracts/tests/src/Memory/Unmapped.antt`, `HasSmallPages`). Some AArch64 kernels use 16 or 64 KiB pages. | Only on 4 KiB-page kernels, which Graviton, Debian and Ubuntu use. This would be a trusted hypothesis |
| Atomics | `max_atomic_size` is 8 and `has_fetch` is false. ARMv8.0 has 8-byte exclusive pairs, and the outline helpers use LSE where the core has it. | Yes |
| Memory model | mir-llvm keeps every access acquire/release or `seq_cst` (`ldar` or `ldapr`, `stlr`, `acq_rel` helpers). [`proofs/src/Replay.antt`](../proofs/src/Replay.antt) proves that every `aarch64.cat` execution of that lowering replays on Rattle's machine, up to a race on a plain access. The step from that race to a run of the machine that faults is assumed: a thread whose reads returned the same values makes the same next access, and an access that no read reaches through `addr`, `data` or `ctrl` happens whatever the read returned ([proof-track.md](proof-track.md), "Without `Weak`"). The `seq_cst`-as-`volatile` obligation is open on both targets. | Yes, with these items added to the trust list |
| Runtime routines | `runtime.c`'s AArch64 code (`svc`, `tpidr_el0`, `clone`, the signal return, the 31 `rattle_aarch64_` system-call functions), and compiler-rt's `lse.S`. Tested only under `qemu-aarch64`, which runs threads with x86-64's ordering. | Trusted, as `runtime.c` is on x86-64 |
| **System calls** | The verdict assumes that each call reads and writes what its row says. AArch64's kernel uses asm-generic's ABI. `runtime.c` converts `struct stat` for `fstat`, `newfstatat`, `stat` and `lstat`, and makes the 29 legacy calls through their successors. Nothing converts the other rows. | **No** |

The hypothesis that fails is "every system call answers as its row in `linux_calls` says". It is
false on AArch64 for at least these rows:

- **`epoll_wait` and `epoll_pwait`.** Each has `Model.outCounted 2 12`: the kernel writes at most
  12 bytes for each event it returns. `struct epoll_event` is packed, and so 12 bytes, only on
  x86-64. The kernel's `include/uapi/linux/eventpoll.h` packs it `#ifdef __x86_64__`, so on
  AArch64 it is 16 bytes. `rattle_aarch64_epoll_wait` passes the buffer straight to
  `epoll_pwait`, and `epoll_pwait` has an AArch64 number. So a proved program that sizes its buffer
  as the row allows gets up to 4 bytes per event written past the end. That is a memory-safety
  failure, not just a wrong answer.
- **`epoll_ctl_add` and `epoll_ctl_mod`** (`Model.inStruct 12`). The kernel reads 16 bytes, 4 past
  the buffer. It takes `data` from offset 8, where x86-64 has it at offset 4.
- **`openat`'s flags.** Four `O_` bits have different values. x86-64's `O_DIRECTORY` (`0o200000`)
  is AArch64's `O_DIRECT`, and its `O_NOFOLLOW` (`0o400000`) is AArch64's `O_LARGEFILE`. So an
  open that a proof relies on not following a link does follow it. This changes the meaning of the
  call but not the shape of its answer. Nobody has checked whether `std` or the compiler sets
  these bits.

Only `stat`, `epoll` and `open` have been compared. The table's other rows have not been audited
against asm-generic's structs and constants.

What would make AArch64 verdicts sound on the same terms as x86-64 ones:

- Either an AArch64 host in the logic, with its own target record and call table that the verdict
  names, or `runtime.c` conversions that show the program x86-64's ABI on every row, as it already
  does for `stat`. For `epoll_wait`, the conversion would read into a 16-byte-per-event buffer and
  pack each event down to 12 bytes.
- An audit of every row, kept as a test beside `target.rs`'s
  `every_call_has_an_aarch64_route`.
- A 4 KiB page size, checked when the program starts.

On top of the x86-64 LLVM list, the trust list would then add `Replay.antt`'s assumed step from a
race to a fault, the `aarch64.cat` facts that herd7 checks (`proofs/litmus/check.sh`), the AArch64
runtime and its conversions, and the 4 KiB pages. Until then, an AArch64 build is unproved.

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
- That no other process has access to a file a program maps, or to its mapped memory (per Jack,
  2026-12-21), and that the program doesn't write or truncate the file through another handle
  while it is mapped. Under it, `std::fs::map_file`'s read-only private mapping means a fresh
  allocation equal to the file when it was mapped, so it is a safe function. `map_file` takes a
  `File` opened read-only and maps exactly the length `fstat` gives, failing if the file is
  shorter once mapped. The pages are reachable only through borrows of the `Mapping`, which unmaps
  on drop. `std` doesn't refuse the program's own other writable handles to a mapped file, so that
  part is assumed, not checked. Breaking the assumption breaks the meaning of the mapped bytes,
  and truncation can end the program with `SIGBUS`.
