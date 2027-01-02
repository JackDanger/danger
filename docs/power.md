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
| No guarantee lost | Yes, for what is shared | The backends are byte-identical to upstream (the diff of `compiler/backend` is empty). The fork changes the front end (syntax, resolve, typeck, elaborate, MIR) only to add Danger's items, which resolve refuses until they are lowered, and for the release-wrap setting above, whose contracts are not yet rechecked ([llvm-backend.md](llvm-backend.md)). |
| Strictly more | Yes | See "The separation". Rattle has threads, atomics, `#[total]` (which assumes fairness to prove termination), and manual AnTT contracts, but no processes, mailboxes, temporal properties, refinement, model checking, or automated SMT-discharged function contracts. Danger adds automated SMT-backed per-function contracts (`#[requires]`, `#[ensures(|ret| ...)]`, `old(...)`, `#[decreases]`, and inductive loop `#[invariant]` / `#[decreases]`) on ordinary Rust and `.dg` functions—including `&mut` parameters and fixed-size arrays (`&[T; N]`, `&mut [T; N]`)—discharged by Z3 with optional `cvc5` confirmation, concrete counterexamples on failure, sound modular summaries at call sites (including `&mut` callees and calls inside `.dg` processes), zero-cost attribute stripping in native/release builds, precondition ablation / tautological-postcondition detection / adversarial cheat-body synthesis in `danger audit`, an AnTT fallback bridge (`#[antt_proof("path/to/File.antt::theorem_name")]`) for `unsafe` / heap functions with static zero-axiom/zero-hole auditing and `antt check --no-cache` verification, and sound `--release` checked-arithmetic elision for proved-no-overflow functions whose callers are verified (proved in [`proofs/src/ContractElision.antt`](../proofs/src/ContractElision.antt)). Both run Rust's `Relaxed` as acquire/release. |
| No speed lost | Yes | The Rattle backends are Rattle's own. The LLVM backend is a second route, faster than Rattle O3 on four of the seven benchmarks in [llvm-backend.md](llvm-backend.md) and level on the contended queue; on `word_frequency` and `generic_dispatch` Rattle O3 is faster, and a build can pick either. |

## Against Rattle community extensions

Several community forks extend upstream Rattle in complementary directions (all Apache-2.0):

- **[Rattle MPE (`punnerud/rattle-mpe`)](https://github.com/punnerud/rattle-mpe)** brings native Apple Silicon builds, a proved ARM64 baseline (building on `roscopeco/rattle`), ARM64 memory-ordering proofs (`arm64/order/`), executable-vs-MIR validation (`M7-validate`), and live code updates. Danger adapts `arm64/order/`'s gated-spawn, dependency-ordered-before, and lock-free handover proofs into [`proofs/src/ArmSpawnOrder.antt`](../proofs/src/ArmSpawnOrder.antt), [`proofs/src/ArmDependencies.antt`](../proofs/src/ArmDependencies.antt), and [`proofs/src/ArmHandovers.antt`](../proofs/src/ArmHandovers.antt), adapts `M7-validate`'s post-link bridge proof into [`proofs/src/ArmPostLink.antt`](../proofs/src/ArmPostLink.antt), and implements full `M7-validate` instruction-level Mach-O64/ELF64 validation in `crates/dangerc/src/arm64_validate.rs` (`danger validate-arm64`, wired into AArch64 `--verdict` builds): decoding atomics, barriers, branches/calls/returns, `STP`/`LDP` stack frames, `ADR`/`ADRP`/`ADD`/`SUB`, and forbidden traps/privileged system registers (`BRK`, `HLT`, `MRS`/`MSR` outside `TPIDR_EL0`, unverified indirect `BR`), enforcing W^X and `LC_MAIN`/`e_entry` invariants, cross-checking per-symbol MIR expectations (`MirSymbolExpectation` + `validate_mir_against_binary`), emitting structured `--json` validation verdicts (`danger-arm64-validate/v1`), and verifying deterministic relinking alongside [`proofs/src/WholeRemainder.antt`](../proofs/src/WholeRemainder.antt) (which proves the linear-integer remainder abstraction used for 100% independent `cvc5` second-solver confirmation across every saved example proof, including all 963 queries of `examples/mpmc_queue.dg`). Where Rattle MPE focuses on single-process ARM64/macOS verification down to machine words, Danger focuses on multi-process concurrency evidence (exhaustive schedule exploration, unbounded SMT induction with independent second-solver replay, weak-memory DRF-SC proofs, unbounded liveness, and mutation auditing) alongside Rattle/LLVM whole-program verdicts.
- **[Maraca (`apenugon/maraca`)](https://github.com/apenugon/maraca)** and **[Maracas (`mysticriverx/maracas`)](https://github.com/mysticriverx/maracas)** add zero-Bazel builds, static zero-axiom/zero-hole AnTT auditing, vacuous-contract detection, lemma/precondition ablation, workspace proof lockfiles (`maraca.lock`), proof-failure git bisect (`maraca bisect`), protected-specification CI checks, and SARIF 2.1.0 CI output (crediting **[`Krshs90/rattle-guard`](https://github.com/Krshs90/rattle-guard)**, MIT). Danger incorporates static AnTT axiom/hole/unproved auditing in `danger check --prove`, vacuous-claim warnings in `danger check`, top-level and `spec`-scoped lemma ablation and adversarial "cheat" contract synthesis (`cheat_accepted`, crediting `Krshs90/rattle-guard`) in `danger audit`, workspace proof lockfiles (`danger lock` / `danger lock --check`, schema `danger-proof-lock/v1`), non-mutating proof-failure git bisect (`danger bisect <good-ref> <file.dg> [--prove | --check]`), `--protect-specs <git-ref>` specification-drift checks with Z3 semantic strengthening (`new => old`), `--sarif` output, and tamper-evident `--receipt <file.json>` proof receipts (`danger-proof-receipt/v1`, crediting `Krshs90/rattle-guard` and `apenugon/maraca`) across `check`, `test`, `audit`, and `prove`.
- **[Open Rattle (`openrattleorg/rattle`)](https://github.com/openrattleorg/rattle)** and **[Rattle Foundation (`rattle-foundation/rattle`)](https://github.com/rattle-foundation/rattle)** maintain community-driven Rattle toolchains and cross-platform targets (Apache-2.0); Danger syncs selected Apache-2.0 backend and library fixes from Open Rattle (see [`NOTICE`](../NOTICE)), and adapts formal target-model proofs inspired by their `ptx-model/`, `spirv-model/`, and `win-model/` architectures into [`proofs/src/PtxScopes.antt`](../proofs/src/PtxScopes.antt) (NVIDIA PTX `CTA`/`GPU`/`SYS` scoped memory ordering and cross-CTA fence non-synchronization), [`proofs/src/SpirvMemory.antt`](../proofs/src/SpirvMemory.antt) (Vulkan/SPIR-V `Workgroup`/`QueueFamily`/`Device` scopes and `MakePointerAvailable`/`MakePointerVisible` chains), and [`proofs/src/Win64Model.antt`](../proofs/src/Win64Model.antt) (Windows x86-64 ABI 32-byte shadow space, 16-byte stack alignment, non-volatile register preservation, and x86-TSO `LOCK`/`MFENCE` store-buffering exclusion).
- **[Guizo (`guizo-lang/guizo`)](https://github.com/guizo-lang/guizo)** (Apache-2.0) and **[RattleX (`rattlex-org/rattlex`)](https://github.com/rattlex-org/rattlex)** (Apache-2.0) harden AnTT soundness against Unicode operator/identifier homoglyph attacks (`5 ≡ 4`) and kernel/parser edge cases; Danger incorporates static Trojan-Source BiDi, zero-width control, and Cyrillic/fullwidth homoglyph detection into `crates/dangerc/src/formal/antt.rs` (crediting `guizo-lang/guizo` and `Krshs90/rattle-guard`, MIT).
- **Other surveyed Apache-2.0/MIT Rattle descendants** — [`xymoxy/rattle`](https://github.com/xymoxy/rattle) (native Apple Silicon Mach-O/ARM64 backend), [`roscopeco/rattle`](https://github.com/roscopeco/rattle) (verified ARM64 baseline), [`chigwell/rattlex`](https://github.com/chigwell/rattlex), [`rattlelang/rattle`](https://github.com/rattlelang/rattle), [`bordumb/rattle-kit`](https://github.com/bordumb/rattle-kit), [`davesnx/rattle-wasm`](https://github.com/davesnx/rattle-wasm), and [`qubitpage/rattle-windows`](https://github.com/qubitpage/rattle-windows) — are tracked alongside upstream `anthropics/rattle`. Danger's ARM64 backend consumes format-1 `.pfacts` (trap elimination, unsigned `param_pow2` shift/mask lowering, `madd`/`msub` fusion, scaled indexed loads, leaf-frame omission, and proved-monotonic `ldr`/`str`/relaxed-LSE lowering) with machine-checked soundness proofs in [`proofs/src/Arm64OptSoundness.antt`](../proofs/src/Arm64OptSoundness.antt) (73 modules, 1,735 declarations admitted, 0 holes/axioms), and beats `xymoxy/rattle -O3` on Apple Silicon across 9-round interleaved medians on `alias_kernel` (430.0 vs 785.3 ms, 1.83×), `collatz` (1,509.2 vs 1,865.9 ms, 1.24×), `ray_tracer` (89.6 vs 103.8 ms, 1.16×), and 1-line incremental rebuilds (19.7 vs 3,864.1 ms, 196×).

## Against Rust

| Part | Holds? | Evidence |
|---|---|---|
| Conservative | **Not yet for every program.** Most of the language, with two differences to know | `union`, `repr(packed)`, `repr(C)` enums with fields and `core::arch` SIMD compile and print what rustc's build prints, with LLVM and with Rattle O3. `asm!` works with LLVM. Rattle's own backends compile it and stop with a message if it runs. Procedural macros and build scripts run for a Cargo package; their trust and gaps are in "What a Cargo build trusts" below. Macro hygiene is kept by renaming, and refused where it can't be kept. The differences: **a panic aborts** unless the program asks for unwinding, which Rattle's native backends (x86-64 and ARM64) and LLVM build ([unwinding.md](unwinding.md#ask-for-unwinding)), and some third-party crates still need source adjustments or do not compile ([rust-reach.md](rust-reach.md)). |
| No guarantee lost | **Only for builds with a whole-program verdict** on x86-64, with Rattle's own backends or LLVM. On AArch64 with `--verdict --backend llvm`, which trusts more (see "AArch64 verdicts"). Not for rustc or `--unproved` builds | Ownership, borrowing, lifetimes, `Send` and `Sync` are checked, and Rattle's borrow checker accepts conditional-return borrows rustc's NLL refuses (Rattle's GUIDE, "Borrow checking"). An unproved Rattle build has known type-checker holes through which safe code can make a borrow `'static`, pass any type as `Copy` or `Send`, or index without a bounds check (Rattle's `docs/THREAT_MODEL_DETAILS.md`, "Safe code can corrupt memory in an unproved build"). A verdict rules those out. A standalone x86-64 `danger build --release` with `rattle`, `rattle-o3` or `llvm` proves the emitted program, runtime included, safe with the trusted compiler against a standard library that Bazel proved without debug assertions, or fails. Rattle's backends ship the executable the verdict compiles; LLVM compiles the whole-program MIR the verdict wrote, checked by its SHA-256, and fails rather than stub a function it can't compile. All six examples and all 14 variants get verdicts, in 3 to 9 s each, and so do `bench/word_frequency.rs`, `bench/generic_dispatch.rs`, `bench/alias_kernel.rs` and `bench/mpmc_handwritten.rs`; a read out of bounds through a raw pointer gets none. Proving costs the release binary nothing measured: on `mpmc_queue`, Rattle O3 ran in 501.2 ms with a verdict against 535.8 ms for `rustc -O`, and LLVM ran `alias_kernel` in 308.8 ms with a verdict against 309.6 ms without, and `mpmc_handwritten` in 536.0 against 533.6 ms. An LLVM verdict trusts more than a Rattle one: mir-llvm's lowering, `runtime.c`, compiler-rt, clang-19 and lld, and the `noalias`, `readonly` and `dereferenceable` facts it takes from `.references` files that the trusted compiler writes but no proof checks, which also assume the program and library obey Tree Borrows, which MIR's semantics doesn't state ([proof-track.md](proof-track.md) plans the proofs that remove these assumptions). Not covered either way: AnTT's own trust base, which the threat model lists. The library's arithmetic wraps on overflow in a release build as rustc's does (`scripts/release-wrap.sh`). A verdict says only that the program is safe: it may still panic or loop. rustc has open soundness holes of its own and no verdict to close them. |
| Strictly more | Yes | See "The separation". Rust can state none of these properties in the language. Its ecosystem has loom and Miri, which explore or check executions of test harnesses. Danger checks the program's own stated invariants, temporal properties and refinements over sequentially consistent executions, and refuses a program whose weak orderings could make that unsound. |
| No speed lost | Mostly, through the LLVM release build | Release builds wrap on overflow as `rustc -O`'s do, and the LLVM path emits Rust's `noalias` (the price: `unsafe` code must obey Tree Borrows). On a quiet host, the LLVM release build is as fast as `rustc -O` or faster on six of seven benchmarks: 307 against 412 ms on `alias_kernel`, 129 against 160 on `word_frequency`, 375 against 400 on `collatz`, and level on `sieve_matmul` and the contended queue. It is behind on `generic_dispatch`, 403 against 324 ms, until a lemma about `split_first_mut` lets it emit `inbounds` on the slice iterator's step. These builds do the same work as rustc's, unlike the rows of the README's table marked as removing it. The numbers and causes are in [llvm-backend.md](llvm-backend.md). On AArch64, Rust's `Relaxed` costs an acquire load (`ldar` or `ldapr`) and a release store (`stlr`) where rustc emits a plain `ldr` and `str`, and acquire-release read-modify-writes, because Rattle's default machine has no relaxed mode. A bare `ldr` is unsound against the machine, which forbids load buffering (`Relaxed.antt`), and so is a bare `str`, which lets a reader see stale data after a flag (`Views.antt`); herd7 checks both. The relaxed store's `str` is implemented behind `mir-llvm --machine weak`, with `tests/weak_stores.sh`, and the `Weak` machine and core's `relaxed_` functions are in the tree. `danger build` does not turn it on: that needs the mapping of `str` stores and `ldapr` loads onto `Weak` ([proof-track.md](proof-track.md)) and a verdict that records its machine. Loads stay `ldar` or `ldapr` and read-modify-writes keep acquire. x86-64 pays nothing. The cost has not been measured on hardware ([llvm-backend.md](llvm-backend.md)). |

## AArch64 verdicts

`danger build --verdict --backend llvm --target aarch64` proves the program as an x86-64 build
does, and compiles the same verified MIR for AArch64. It is not the default for a `--release`
AArch64 build. A verdict proves the whole-program MIR safe against a host: `linux_host` in the
fork's `logic/linux/host/src/Host.antt`, whose target is `x86_64` and whose call table,
`logic/linux/calls/src/Rows.antt`, is x86-64's. The AArch64 build keeps that host, so there is one
MIR, one library proof and one table. The runtime makes AArch64 Linux behave as that host at the
system-call boundary, as it already did for `struct stat`. Paths below are under `rattle/rattle/`.

| Where the target could matter | On AArch64 |
|---|---|
| Layout | mir-llvm's `layout.rs` reads no target. The `Target` record's layout fields (8-byte pointers aligned to 8, integers aligned to at most 16, little-endian) are AArch64 Linux's too. |
| Pointer size | 64 bits on both. |
| Page size | `Target.page_size` is 4096. AArch64's `runtime.c` reads `AT_PAGESZ` as it starts and exits 126 unless it is 4096. That costs one comparison per auxiliary-vector entry, once. |
| Atomics | `max_atomic_size` is 8 and `has_fetch` is false. ARMv8.0 has 8-byte exclusive pairs. |
| Memory model | Every access is acquire/release or `seq_cst` (`ldar` or `ldapr`, `stlr`, `acq_rel` helpers). [`proofs/src/Replay.antt`](../proofs/src/Replay.antt) proves that such executions replay on Rattle's machine, up to a race on a plain access. |
| System calls | Every one of mir-llvm's 302 calls was compared with the arm64 kernel ABI. 41 differ and go through runtime functions. The other 261 have the same structs, constants and argument order. `target.rs` lists both groups, and a test checks that each call is in exactly one. |

The 41 calls that the runtime converts:

- **29 legacy calls with no arm64 number.** Each goes through its successor, as before: `open`, the
  `stat` family, `pipe`, `dup2`, `poll`, `select` and the rest.
- **`struct stat`.** `fstat` and `newfstatat` write x86-64's 144-byte layout.
- **`epoll_event`.** It is 12 bytes, packed, on x86-64 and 16 bytes on arm64. `epoll_wait`,
  `epoll_pwait` and `epoll_pwait2` receive up to 128 events in a 16-byte stack buffer and pack them
  into the program's buffer. Returning fewer events than are ready is one of epoll's own answers.
  `epoll_ctl_add` and `epoll_ctl_mod` widen the 12-byte event before the call.
- **`O_` flags.** `O_DIRECT`, `O_LARGEFILE`, `O_DIRECTORY` and `O_NOFOLLOW` occupy the same four
  bits on both targets, permuted. The runtime maps x86-64's bits to arm64's for `open`, `openat`,
  `openat2` (in `open_how`, copied, with sizes up to 64 bytes), `pipe2` and `mq_open`, and maps the
  result of `fcntl_getfl` back. `O_TMPFILE` follows from its `O_DIRECTORY` bit.
- **`semid64_ds`.** x86-64 pads it to 104 bytes, and arm64's has 88. `semctl_stat` reads the
  generic layout and writes x86-64's.

The audit found every other row the same on both targets:

- the IPC structs other than `semid64_ds` (`msqid64_ds` is 120 bytes on both), `statfs`,
  `rusage`, `termios`, `flock`, `timex`, `ucred`, `linger`, `mq_attr`, `open_how`, `iovec`,
  `msghdr` and `sigset_t`;
- signal numbers, errno values, ioctl numbers, socket levels and options, the `AT_` flags, and the
  `CLOEXEC` and `NONBLOCK` flags of `eventfd2`, `signalfd4`, `timerfd_create`, `inotify_init1`,
  `epoll_create1`, `dup3`, `socket` and `accept4`.

`fadvise64` and `sync_file_range` take the same arguments in the same order on 64-bit arm64. The
x86-64 layouts were read from the uapi headers of an x86-64 host. The arm64 layouts come from
asm-generic and arm64's `asm/` overrides; they were not compiled for arm64 to check them.

On top of the x86-64 LLVM list, an AArch64 verdict trusts:

- **The system-call converters:** `runtime.c`'s 41 `rattle_aarch64_` functions and the audit that
  sorted the other 261 as the same.
- **The page-size check** in `rattle_start`.
- **The rest of the AArch64 runtime:** `svc`, `tpidr_el0`, `clone`, the signal return, and
  compiler-rt's `lse.S`.
- **The memory-model mapping.** The `aarch64.cat` facts that herd7 checks
  (`proofs/litmus/check.sh`). The step from a plain race to a run of the machine that faults,
  which `Replay.antt` assumes: a thread whose reads returned the same values makes the same next
  access, and an access that no read reaches through `addr`, `data` or `ctrl` happens whatever the
  read returned ([proof-track.md](proof-track.md)). The `seq_cst`-as-`volatile` obligation, open on
  both targets.
- **Tests of the ordering on hardware.** `scripts/arm-hardware.sh` runs on GitHub's ARM machines
  (Neoverse), where plain accesses show the reordering and no build shows one that its orderings forbid. That is
  evidence and no proof. Every other AArch64 test runs under `qemu-aarch64`, which orders memory as x86-64 does.

The standalone and Cargo verdict scripts check for the AArch64 runtime converters before linking.
Standalone LLVM verdict records include the target in their keys and provenance.

## What a Cargo build trusts

A Cargo project can run dependency code before the selected compiler sees the program
([rust-reach.md](rust-reach.md), "Cargo, build scripts and procedural macros"):
- **The build machine trusts every build script and procedural macro,** exactly as `cargo build`
  does. They run here, unsandboxed, with the user's privileges.
- **The program's checks trust neither.** A macro's output is source text, and a build script's
  cfgs, environment and files are inputs. The fork checks the code that results as it checks any
  code. A bare `danger build` of a Cargo package uses the LLVM backend without a proof, and says
  `(unproved)`. Pass `--verdict` for proof checking, even with `--release`. Library checks stop at crate proofs.
  If `--trust-deps` allows a dependency to go unproved, the executable has no whole-program
  verdict. See [Cargo proof scope](backends.md#cargo-proof-scope).
- **Fidelity to rustc is trusted, not proved.** That covers the rewriter that decides which calls
  are procedural macros, configures a derive's input and splices the output, and the expander that
  carries token streams as text. `mixed_site` hygiene is kept by giving definition-site locals
  fresh names. A wrong renaming fails to resolve, which is loud. Labels that collide, and format
  strings that capture a renamed local, are refused ([rust-reach.md](rust-reach.md), "Hygiene").
  `def_site` is not available to the host's macros.

## The separation

Every program below is compiled without complaint by `rustc -O`, by Rattle's compiler (as an
unproved build, since none of them carries Rattle contracts) and by the LLVM backend, and every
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
- **Memory orderings** (`AcquireOrder.antt`, `LoadBuffering.antt`, `PtxScopes.antt`, `SpirvMemory.antt`, `Win64Model.antt`): from the ARMv8 model's
  stated facts, acquire loads make program order plus reads-from acyclic, so there is no load
  buffering. Store buffering is not ruled out by this; the checker refuses programs whose weak
  orderings race. A stronger ordering only removes executions. Target-specific formal models also
  cover NVIDIA PTX scoped orderings (`CTA`/`GPU`/`SYS`), Vulkan/SPIR-V availability-visibility
  (`MakePointerAvailable`/`MakePointerVisible`), and Windows x86-64 ABI & x86-TSO `LOCK`/`MFENCE`
  ordering.
- **Races** (`Races.antt`, `Rc11.antt`): the prototype's partial happens-before tracking reports
  every race the full relation has, and its edges are RC11 happens-before edges.

## What is not proved

These are trusted, and each is named here so nobody mistakes it for proved:

- That both checkers and `danger prove` split a coarse step at a lock acquire when they judge liveness. Without the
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
- That sends always complete, as the proofs assume. Native mailboxes have no bound, so a send never
  blocks, and a receiver that falls behind uses memory without limit.
- That the prototype's step semantics is an instance of RC11, which its DRF-SC refusal relies
  on, and RC11's program-level DRF-SC theorem itself, which is cited. `Rc11.antt` proves that the
  five orderings are RC11's modes, that the checker's happens-before edges are RC11's, and that an
  execution with no race at all is SC. It also checks that one execution is not enough when
  `seqcst` accesses race: the refusal is sound only because it looks at every SC execution.
- The LLVM lowering (about 5,450 lines of Rust), LLVM, lld and the C runtime. `differential.sh`
  tests them against Rattle's backends and its MIR interpreter; they are not proved.
- Both explorers: the prototype's, and the one being built from Rattle's interpreter
  ([rattle-fork.md](rattle-fork.md), F3).
- That no other process has access to a file a program maps, or to its mapped memory, and that the program doesn't write or truncate the file through another handle
  while it is mapped. Under it, `std::fs::map_file`'s read-only private mapping means a fresh
  allocation equal to the file when it was mapped, so it is a safe function. `map_file` takes a
  `File` opened read-only and maps exactly the length `fstat` gives, failing if the file is
  shorter once mapped. The pages are reachable only through borrows of the `Mapping`, which unmaps
  on drop. `std` doesn't refuse the program's own other writable handles to a mapped file, so that
  part is assumed, not checked. Breaking the assumption breaks the meaning of the mapped bytes,
  and truncation can end the program with `SIGBUS`.

## Verified pipeline additions (2026-12-30)

- **Format-2 MIR-bound `.pfacts`**: `mir-llvm --proof-facts` and `arm64/src/pfacts.rt` accept `format 2` files binding each target to its canonical `mir_sha256` (`bind <path> mir_sha256 <64-hex>`), rejecting unbound format-1 external files and 1-bit digest mismatches before emitting `nsw`/`nuw`/range/trap-elimination or relaxed atomics.
- **Hardened AnTT & `--dual-kernel`**: `rattle/antt/` incorporates Apache-2.0 elaborator/lexer/wire soundness fixes (`E269`, `E280`, `E288`, `E307`, P0-04 LEB128/header/u32 checks, and fullwidth/heavy Unicode operator homoglyph rejection). `danger prove --dual-kernel` and `danger check --prove --dual-kernel` independently recheck `proofs/` and `#[antt_proof]` modules through the elaborator-free `antt-core` kernel (`74 module(s), 1,744 declaration(s)` admitted with 0 holes/axioms; `140 modules, 12,766 items` rechecked by `antt-core`).
- **`SplitFirstMutInbounds.antt` & AArch64 `--machine weak`**: `proofs/src/SplitFirstMutInbounds.antt` proves `split_first_mut` / `with_addr_inbounds` GEP inbounds and `Option<&mut T>` niche-check redundancy (0 holes, 0 axioms). `danger build --verdict --machine weak` wires `Weak` relaxed-atomic lowering (`store atomic i64 ... monotonic` -> plain `str` on AArch64 vs `stlr` under `acquire-release`) with `machine=weak` recorded in verdict provenance and isolated cache keys.
- **Flagship audits & cheat regression tracking**: `examples/postgres_group.dg` (211 breaks closed) and `examples/postgres_lmgr.dg` (184 breaks closed) both exit `0` (`STRONG`) under `danger audit --brief`. `danger audit --suggest` emits Z3-verified `#[ensures(...)]` clauses that rule out `cheat_accepted` bodies, and `--refuse <file>` persists rejected cheats as regression checks.
- **Refreshed self-hosted Apple Silicon toolchain**: Stage 1 → Stage 2 native `arm64-macos` self-host (`93.7 MB`, `codesign --verify` OK), packaged via `scripts/package-rattle-toolchain.sh` (`48.7 MB`, `sha256` verified), passes `check_native.py` 20/20 (`--baseline` + `-O3`) and `danger validate-arm64 --allow-traps` (`wx_ok: true`, `ldaxr: 0`, `stlxr: 0`, `rmw_acq_rel: 22`, `cas_acq_rel: 22`, `violations: []`).
- **Automated AArch64 `--verdict` MIR-symbol validation, deterministic relink & receipt embedding**: AArch64 standalone and Cargo `--verdict` builds automatically extract `MirSymbolExpectation`s from companion LLVM IR, verify deterministic double-relink (`DANGER_ARM64_RELINK_CHECK`), run `danger validate-arm64`, and bind `arm64_validate_digest` + `relink_deterministic` into `--receipt` JSON (`12/12` `arm64_validate` + `4/4` `receipt` tests).
- **LLVM runtime object caching & intrinsic-fallback diagnostics**: `mir-llvm/compile.sh` content-hash-caches the 31 C runtime objects (3.3× faster warm builds: `2418.2 ms` cold → `732.2 ms` warm on `x86_64`, verified by `scripts/test-llvm-runtime.sh`), and `mir-llvm` reports any SIMD/crypto intrinsic call sites that fall back to portable bodies due to missing `#[target_feature]` (`58/58` `mir-llvm` tests).
- **Checker state-space reduction & Cargo package auditing**: Same-step `choose(..)` deferral and backward-CFG dead-local elimination reduce a 3-worker looping `choose(0..4)` model from `2,661` states / `20,268` transitions to `105` states / `639` transitions (**25.3× fewer states, 31.7× fewer transitions**). `danger audit examples/mixed_cargo --brief` now stages Cargo packages and exits `0` (`STRONG`, 13 breaks closed).
- **Native Apple Silicon ARM64 release benchmarks (9-round interleaved medians, bit-for-bit identical stdout)**:
  - `collatz`: `rustc -O` `446.68 ms` | Danger LLVM `448.71 ms` (`1.00×` vs rustc, `3.56×` faster than `rattle -O3` at `1595.36 ms`)
  - `alias_kernel`: `rustc -O` `441.44 ms` | Danger LLVM `475.09 ms` (`0.93×` vs rustc, `37.1×` faster than `rattle -O3` at `17630.33 ms`)
  - `sieve_matmul`: `rustc -O` `41.33 ms` | Danger LLVM `44.63 ms` (`0.93×` vs rustc, `13.8×` faster than `rattle -O3` at `618.07 ms`)
  - `word_frequency`: `rustc -O` `186.29 ms` | Danger LLVM **`134.97 ms`** (**`1.38×`** faster than `rustc -O`, `2.99×` faster than `rattle -O3` at `404.18 ms`)
  - `generic_dispatch`: `rustc -O` `594.16 ms` | Danger LLVM **`337.91 ms`** (**`1.76×`** faster than `rustc -O`, `4.53×` faster than `rattle -O3` at `1530.78 ms`)
  - `mpmc_handwritten` (`--machine weak`): `rustc -O` `679.51 ms` | Danger LLVM **`664.97 ms`** (**`1.02×`** faster than `rustc -O`, `1.07×` faster than `rattle -O3` at `711.30 ms`)
- **Proof-pipeline, prover, CI, and target completeness**:
  - `danger lock --verify` re-verifies every locked `.dg`/`.rs` entry via `danger prove --check --brief` (catching stale/tampered `.proof` files even if `danger.lock.json` is re-hashed), `danger bisect` recursively extracts multi-file `use`/`#[path = "...dg"]` dependencies at every commit, `danger prove --spec --cases` honors `DANGER_Z3` even with `PATH=""`, and `danger audit` cheat synthesis tests `u64::MAX`/`i64::MIN`, `x ± 1`, `Some(0)`, and `Some(x)`.
  - The unbounded prover now handles `Vec::with_capacity(..)`, `const` array/slice tables, string/byte-string literals, and bitwise `!` of untyped integer literals (`let m = !255; store x = v & m;`); `danger audit` writes and checks mutated `machine` blocks.
  - `danger check --gates` and `danger coverage --jobs` run in parallel with deterministic output ordering, every `--verdict` JSON stamps `input_sha256` and `binary_sha256`, tuple/generic structs with arrays >32 derive `Default` via `std::array::from_fn`, and read-only hoisted locals in `aux` blocks are borrowed instead of cloned.
  - `scripts/backends.sh` runs A/B backend comparisons locally on ARM64/Apple Silicon without `DANGER_BUILD_HOST`, `danger check --memory-model ptx|spirv` checks GPU scoped synchronization (`cta`/`workgroup`/`gpu`/`device`/`sys`), and `danger validate-win64` validates PE32+ x86-64 W^X, 32-byte shadow space, 16-byte stack alignment, and non-volatile register preservation (`Win64Model.antt`).
