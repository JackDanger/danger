# Danger on Rattle: the fork plan

Danger's fork of [`anthropics/rattle`](https://github.com/anthropics/rattle) lives directly in
[`rattle/`](../rattle/) inside this repository (folded in from `JackDanger/danger-rattle`). The fork
keeps Rattle's front end, borrow checker, MIR, backends, query engine and proofs. It adds Danger's
syntax ([syntax-v3.md](syntax-v3.md)), a library that gives the syntax its native meaning, and an explorer
that gives the same MIR its model meaning. A second backend, on LLVM, reads the same MIR for
release builds on any architecture; [syntax-v3.md](syntax-v3.md) sets the rules that keep one
meaning across backends. The standalone LLVM path in [roadmap.md](archive/roadmap.md) is the fallback if
the fork cannot be built or kept up.

Paths below are relative to `rattle/rattle/` in this repository.

## Build host

**Building Rattle needs a host with 32 GiB of memory, 12 cores and 100 GB of disk.**
- **Steps:** `bootstrap.sh` builds AnTT with Cargo, runs the AnTT reference front end (stage 1,
  about two hours), and then builds the full compiler twice, at dev and at O3. The two O3 builds
  must match byte for byte.
- **Memory:** resolving `std`'s names in stage 1 takes 17 GB whatever `JOB_MEMORY` says
  (`reference/stage0/README.md`), and the test suite needs 32 GiB.
- **Rebuilds:** once a trusted `build/rattle` exists, `./bootstrap.sh build/rattle` rebuilds in
  about 19 minutes on such a host, and `dev/fastloop.sh` builds a dev compiler from it in seconds
  (below).
- **No shortcut:** the repo publishes no prebuilt compiler and no proof cache.
- **Proofs:** a verdict needs the standard library proved by Bazel with the same compiler: the
  seven crates and `//tests/first_programs/word_frequency`, with `--remote_download_outputs=all`
  so the disk cache materializes every file a kit takes, and with
  `--//bazel:library_debug_assertions=false` for a release library. `scripts/rattle-proof-kit.sh`
  (`--release-library` for the release one), run on the host, hard-links that compiler, the
  library's contracts and theorems and the checked logic into `$DANGER_FORK_ROOT/proofs/<hash>`, and
  `scripts/rattle-verdict.sh` proves programs against `current`, or `current-release` for a release
  build. A kit must prove a trivial program and refuse a read out of bounds before
  it is linked, so a bootstrap that Bazel hasn't followed leaves the last good kit in place. A kit
  also holds the library's sources, which must rebuild the proved interfaces and bodies byte for
  byte, and their `.references` for LLVM verdicts; `--extend KIT` adds them to an older kit.

The fork's CI must run on that host, since nothing smaller can run the gate.

Point `DANGER_BUILD_HOST` at a shell on that host, and the scripts run there.

- **Iterate with the fast loop; prove with the bootstrap:**
  - `dev/fastloop.sh TRUSTED_RATTLE` is stage 3 of the bootstrap alone, run by a trusted
    compiler: no prover, no O3 and no stage comparison. A one-line edit in `compiler/syntax` gives
    a usable compiler in about 15 s, against about 19 minutes for the bootstrap.
  - The dev compiler runs `rattle mir`, `rattle interpret --explore` and `rattle build
    --unproved` (`dev/smoke.sh`). Bazel's rules take it with `--//bazel:rattle=//build/fast:dev`.
  - A dev compiler proves nothing. The trusted bootstrap has to pass on the exact commit before
    a release.

## Principles

1. **Minimize backend changes.**
   - All model meaning comes from desugaring into ordinary Rattle that calls a Danger library.
   - `compiler/backend` differs from upstream only for isolated opt-in features (such as `--panic unwind`, gated off under the default `--panic abort`), keeping upstream speed and correctness fixes straightforward to merge.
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
| Speed from LLVM's optimizer | Its own O3 code generator; generics may run through witness tables unless specialized | Unmeasured. F2's gate compares against rustc, and a miss sends the native build to the LLVM fallback in [roadmap.md](archive/roadmap.md) for release builds. |
| Many targets (AArch64, macOS, Windows, embedded) | x86-64 Linux, aarch64 Linux, and arm64 macOS | Partial. Windows and embedded targets remain LLVM/rustc only; ARM is where weak memory orderings cost the most, so adding it is also when `Relaxed` and acquire/release become worth modeling. |
| `Relaxed` atomics | Strengthened to acquire/release | Five orderings in the grammar, modeled by both explorers and emitted exactly by LLVM ([syntax-v3.md](syntax-v3.md)). |
| Unwinding, `catch_unwind`, destructors on panic | Panics abort by default; `--panic unwind` enables native two-phase unwinding on x86-64 and ARM64 (`docs/unwinding.md`) | Matches Danger's abort default and supports Rust-style unwinding when requested. |
| Run-time overflow and bounds checks | Proof obligations in plain Rattle; run-time checks in the Rust dialect | Process bodies are written in the Rust dialect until Danger's steps carry contracts. |
| Compile-time errors for types that are too large or recursive | Some abort at run time in generic code | Inherited. The checker reports such an abort as an assertion failure, but only within the model's bounds. |
| crates.io, Cargo, build scripts, procedural macros | None | Inherited. A Danger program can use only Rattle's standard library and what is vendored as source. |
| `union`, `repr(packed)`, `asm!` | Missing | Inherited. `static mut` and `include_bytes!` are in the Rust dialect only; Danger's `shared` state never needed `static mut`. |
| Line tables and unwind tables for debuggers and profilers | Function names only | Inherited, so a native-side failure has no source line. The model side is unaffected: its traces name source lines. |
| Maintenance, tooling, community | A research preview, unmaintained | The fork carries Rattle alone. Keeping backend diffs minimal and gated keeps upstream fixes mergeable if any arrive. |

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
gives Danger five orderings, with `seqcst` as the default. Both explorers run
each as written, over a history of the writes to each atomic
([explorer.md](explorer.md#relaxed-accesses)). The dev backend runs `relaxed` as acquire/release,
which only narrows behavior. LLVM emits each ordering exactly.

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
- **The prototype's route to the same backends:** `danger build --backend rattle|rattle-o3|llvm`
  compiles the prototype's emitted native Rust with the fork, and `scripts/backends.sh` compares
  every example with the rustc build. That measures the gate's backends before the desugaring
  exists, but Rattle then checks the emitted Rust, not Danger's syntax. A release build with
  Rattle's own backend also carries a verdict: Rattle proves the emitted file safe against the
  proved standard library, and the executable is the one the verdict compiles
  ([backends.md](backends.md)).

#### Design

**Where the lowering runs.**
- A `.dg` file is its own extension in the driver. `expansion::lower_danger` reads the proved
  parser's tree of the file and of each body, and writes the same file as plain Rattle in the Rust
  dialect; the driver then erases its `cfg`s and parses that text afresh, as for any file. A file
  the parser cannot read is not lowered, and the parser's errors are the build's: nothing is
  dropped to make a file compile, so predicates reach the model build as written. The file's stem
  names the program in the line `main` prints at the end, as the prototype's does.
  - No pass from `resolve` on knows Danger, the parser's theorem covers the tree they read, and
    the MIR is ordinary MIR that calls `std::danger`.
  - Each item and statement is rewritten in place. Its own text and its children's keep their
    lines, the glue has no line breaks, and what is generated for the whole file goes after its
    last line, so every error names the `.dg` line.
  - The lowering returns a source map with its text: each piece copied from the file keeps its
    place, and each rewritten form stands for its whole span. An error is shown in the file as
    read, at the copied text it names, or else at the innermost rewritten form around it.
- This is the erasure's route, not `elaborate`'s. A typed lowering would add Danger's nodes to
  `typeck`, `elaborate` and their proofs and give the same MIR. `resolve` and `typeck` keep their
  refusals, so Danger syntax in a `.rt` or `.rs` file is still refused there.
- A `.dg` file has the Rust dialect's settings until the Danger dialect exists, and `cfg(feature)`
  holds in it as in a `.rs` file. That is the prototype's meaning too, since rustc compiles its
  output.

**What calls `std::danger`.** The module is in the Rust dialect, proved safe like the rest of
`std`, and is `danger-rt`'s native runtime ported:
- `Mailboxes<M>`: a queue of `(sender, message)` per process under a `Mutex`, and a count of its
  sends. `send` appends, counts and wakes; `receive` reads the count, takes the oldest message
  that a filter accepts, and otherwise sleeps on the count, for good or until a deadline. The lock
  is never held across a sleep, so the explorer never finds it taken and spins.
- `Pid<M>`, `Sender`, `NoMailbox`: as in `danger-rt`.
- `Gates`: the start gates of `dormant` processes.
- `lock`, which waits on the lock's `Condvar` until its condition holds, and `Locked`, whose drop
  unlocks and wakes every waiter.
- `spin_wait`, for `load .. until`, and `choose(lo..hi)`, a thread-local xorshift.

The file's generated part is `__DgGlobals`, one field per `shared` item (an atomic, an array of
atomics, or a `Mutex` with its `Condvar`), leaked once by `main` and passed to every process as
`&'static`; `__DgMessage`, one variant per mailbox type, with `__DgEnvelope` and `__dg_addressed` so
a send is type-checked against its receiver; `pid` functions; one function per `proc` or `machine`,
named `proc_NAME`, taking the globals, the mailboxes, the gates, its own index and its set index;
and a `main` that spawns each member as a thread named `NAME[k]`, joins the non-daemon ones, then
the `dormant` ones that were started, and exits 0. These are the prototype's names, so the explorer
finds a process by its function and a mailbox operation by its call into `std::danger::Mailboxes`.

**Statements.** Each is the prototype's native text:
- `load`, `store`, `swap`, `fetch`, `cas`, `cas_weak` and `fence` call the place's atomic with
  the written orderings. A `cas` with one ordering fails with the strongest load ordering that
  ordering implies, and `fetch +=` and `-=` check overflow when debug assertions are on.
- `load .. until |v| C` spins with `spin_wait` until a load satisfies `C`.
- `send to T: m;` wraps `m` in `__Message`; `T` of the form `set[k]` or `name` names a process.
- `receive` passes a filter that refuses the deferred patterns, then matches its arms, binding
  `from` as a `Pid<R>` or a `Sender`. `else after d` waits `d`, a bare `else` 20 ms; a message no
  arm takes panics.
- `lock g = m until C { .. }` binds `g` to `&mut` data for the block; `choose { a => .. }` picks
  its branch with `choose(0..n)`; `start s[k];` opens a gate.
- A `machine` is the prototype's `proc`: its `var`s are locals, and a loop runs a state's `entry`
  on arrival and then one `receive` over its handlers, whose `goto` sets the next state.

**What erases natively:** `aux` items, blocks and `let`s, `announce`, `invariant`,
`transition`, `property`, `fair`, `spec`, `refines`, `monitor`, `model`, `expect`, `#[model]`
items, and the clauses and laws of procs, machines and handlers. `label NAME;` stays, as a call
of `std::danger::label("NAME")`, which does nothing and inlines away at O3, so the MIR keeps the
point a property names. A `param` is a `const` and a `variant` a `const` that `cfg(feature)` sets.

**Names.** Every generated name starts with `__dg_`, except `proc_NAME`; library paths are
written `::std::danger::..`, and each spliced expression is parenthesized. A `.dg` item whose name
starts with `__dg_` or `proc_` is refused.

**The model build.** `rattle mir --danger-model` gives the crate it lowers the feature
`danger_model` (`expansion::DANGER_MODEL`), and a `.dg` file lowered with it keeps what a native
build erases; `rattle interpret --explore` runs that MIR. No other step takes the flag, so a
release binary carries none of this.
- No `invariant`, `property` or `refines` mapping may read a mailbox or a lock: both builds refuse
  it, because coarse and fine checking agree on liveness and refinement only if none observes one
  (`proofs/src/Stuttering.antt`).
- The values of the unnamed `model { P = v; }` replace those of its `param`s, lock levels
  included. A named `model NAME { .. }` is chosen by the build's feature `NAME`, as a variant is,
  and its values replace the unnamed one's; the build then states only the `expect` lines that
  name it, and a build with no named model only those that name none.
- `#[native]` items leave the model build, and `#[model]` items the native one.
- `aux` items are the fields of `__DgAux`, kept in `__DgGlobals.__dg_aux`, a
  `std::danger_aux::Aux`. An `aux { .. }` block runs as one call of `Aux::with`, an `aux let`
  binds what one such call returns, and an `aux` name anywhere else is refused. `aux` code reads
  a `shared` atomic with `std::danger_aux::peek`, unless a pattern around it binds the name, and so
  does a macro's text, `"{x}"` included. The program has no `aux` code, so the explorer records no
  access that it makes: it sees the newest values, races with nothing and orders nothing.
- The explorer ends a step just before a call into `std::danger` and runs the whole call in the
  next one; after any other visible operation it ends the step at once. So a model build runs
  each atomic operation as one call, `std::danger::model::operation(|| ..)`, with its place and
  operands bound before it, and a step is an operation and the code after it up to the next:
  `aux` code belongs to the step of its process's last operation. `std::danger_aux` stays out of
  `std::danger` for the same reason, and the options mark it, `std::lang::rust::sync`,
  `std::sync::mutex` and `os::lock` opaque, so `Aux::with` and its lock run inside the step.
- `label NAME;` calls `model::at_label`, which stores `model::label_id("NAME")` in its process's
  slot of `std::danger::model::Model`, and then `model::leave`, which clears it. A step ends
  between the two, so `p[i].at(NAME)` holds while the process stands at the label, as in
  `danger check`. The
  lowering works out each label's number itself, so no step hashes a name. A `proc` whose body
  returns calls `model::finish`, and `p[i].done()` holds from then on; `p[0]` names a `proc`
  with no index.
- A model build's `main` joins its daemons too, so a run goes on while they can move. The
  options name them with `--daemon PROC,..`, for the explorer to take a state where every
  thread left is a daemon blocked forever as the run's end, as `danger check` does.
- A function's parameters shadow `aux` names in its body.
- Each `invariant` is lowered as a predicate: a `shared` atomic or array element is read with
  `danger_aux::peek`, an `aux` name reads `__DgAux`, `p[i].at(NAME)` asks the model, and
  `forall`/`exists n in SET { .. }` runs over the set's process indices or any iterable. The
  invariants together become `__dg_violated`, which names the first false one; `main` publishes
  it with `std::danger::model::publish` before it starts a process. Each is also the crate's
  `__dg_invariant__NAME() -> bool`, which `--invariant` can name so that a report names it.
- A predicate may read a process's own variable, `node[i].active`, `n.active` for `n` over a
  process set, or `p.active` for a single process. The variable must be declared at the top of the
  `proc`'s body, with a type or a value that shows it, or be a machine's `var`; its type must be
  `Copy`. After the declaration `danger_aux::expose` puts the variable's address in a
  `danger_aux::Slot` of `__DgAux`, so a predicate reads the variable itself, however the process
  changes it. Before the declaration a predicate reads a blank value, 0, `false`, the first variant
  or `Default`'s, and after the process it reads the last value.
- `sent(M from p[i] to q[j])`, `received(..)`, `waiting(..)`, `behind(K, M)` and `forall M in sent
  { .. }` are no forms of the syntax, so `danger/messages.rt` rewrites each to a macro of the same
  length before the file is parsed, which keeps every span. Claims about what was sent or received read sets in
  `__DgAux`, which the process adds to in the step of its `send` or `receive`. Only variants that
  some claim asks about are kept, in order, so that runs which differ only in when a message was
  sent reach one state. An unordered mailbox forgets who sent a message, so only a claim about what
  was sent may ask that of one. `waiting` reads the mailboxes. To compare and keep messages, a model build derives `Clone`,
  `PartialEq` and `PartialOrd` on their types. A `lemma` is for `danger prove`, so it is erased.
- Each `property` gives the crate one function per side, judged as an invariant is:
  `P leads_to Q` is `__dg_from__NAME` and `__dg_to__NAME`, `always eventually P` is
  `true leads_to P`, `eventually always P` is `__dg_to__NAME` alone, and `eventually P` leads to
  `P` from the first state, before `main` publishes. `property NAME for i in A..B` is one property
  per `i`, `NAME__i`, so its ends must be integers or `param`s with integer values. Before any
  process starts, `main` prints `danger: explore OPTIONS` on stderr through
  `std::danger::model::explore`: an `--invariant` per invariant, a `--leads-to` or
  `--eventually-always` per property, and `--fair` with every proc but the `unfair` ones when
  there is one, naming each function by the crate's name. `fair strong PROC;` adds `PROC` to
  `--strong` when there is a property, as `danger check`'s `is_strong` makes every member of
  `PROC` strongly fair; `fair strong` on one member or a label is refused, since `--strong` takes
  whole procs. `fair weak` changes nothing: each proc that is not `unfair` is weakly fair.
- A `transition` reads `shared` atomics as they were, `old.NAME`, and as they are. The crate gets
  `__DgView`, the shared atomics as plain data, `__dg_view() -> __DgView`, and
  `__dg_next(old: &__DgView, new: &__DgView) -> bool`, which holds when every transition does
  (`__dg_transition_violated` names the first that doesn't). These are the mapping and the `next`
  of a refinement check whose `__dg_init` always holds, and the options name the three with
  `--refines`.
- A `monitor` is a field of `__DgAux` holding its state and `var`s, and its handlers are one
  function, `__dg_on_NAME`, that matches the state and the event. `announce(e)` in `aux` code
  calls it through `__DgObserve`, the trait every observed type implements, inside the same
  `Aux::with`; an `assert!` there fails the step as any panic does. `NAME.var` in `aux` code reads
  a monitor's `var`. A `hot` state, an `entry` and two monitors that observe one type are refused.
- **The explorer's hook** is `std::danger::model::violated() -> Option<&'static str>`, judged in
  the first state and after every step, as `--invariant` functions are; `--invariant
  std::danger::model::holds` judges the same through the existing option. The check never waits:
  positions are atomics, and `aux` state is read with a `try_lock`, which is busy only while a
  process is inside `aux` code; the check passes over such a state, which is not one of the
  program's own. Explore with the options `main` prints.
- Each `expect` line whose variants are exactly the build's features prints
  `danger: expect VERDICT [PROPERTY]` on stderr, through `std::danger::model::expect`, before any
  process starts.
- Not lowered yet: `refines` and `spec` items stay erased.

**Lock levels are checked at the lowering.** `shared m: Mutex<T> level N` records `N`, which must be
an integer literal or a `param`. A `lock` lexically inside another `lock`'s body must take a
strictly lower level, and inside a leveled lock's body a `receive`, a `load .. until`, a
`lock .. until` and a lock with no level are refused. Calls are followed: each function of the file
has a summary, the lowest level it locks, whether it locks without a level and whether it waits,
through every function it calls, to a fixed point over recursion; a call under a leveled lock is
checked against its callee's summary as a `lock` there would be. A function reaches `shared`
state through a first parameter the lowering adds, `__dg_g`, and every call by name passes it; a
function passed as a value keeps that parameter in its type, which the type checker holds against
the place it is passed to.

**What the lowering refuses**, each with its own message at the form's line:
- what the parser takes more loosely than v3: a `choose` arm with a guard, a pattern that is not a
  name, a body that is not a block, or a repeated name; a `receive` whose `else` is not last, or a
  second `else`; `aux` or `param` without an initializer; `fair` with a word that is not `weak` or
  `strong`; an atomic place that is not a `shared` name or one element of a `shared` array; an
  ordering that is not one of the five, or more orderings than the operation takes (each message
  names the operation); `store` or `swap` with an operator, or `fetch` with `=`; `forall` or
  `exists` outside a predicate;
- a statement out of place: `send` or `receive` outside a `proc` or `machine`, `goto` outside a
  handler or to no state, and an atomic operation or `lock` in a program with no process, which
  has no `shared` state to reach;
- a program that has its own `main` beside a `proc`, or a `mod`: the process table, the
  mailboxes' message type and `main` are built per file, so a Danger program is one file;
- `start` of a set that is not `dormant`, a statement after a `goto`, and `send`, `receive` or
  `goto` inside a closure.

**Open:** errors in the glue after the file's last line have no place in the file; `shared` items
are fields of one leaked struct, as in the prototype, not statics, so the explorer sees one block;
and integer `as` keeps the Rust dialect's truncation, which the Danger dialect will make a
checked conversion.

**The check:** `scripts/fork-native.sh` builds every example with the fork twice, from its `.dg`
and from the Rust `danger emit` writes, runs both with no variant and with each variant, and
compares exit status and observable output.

### F3: the explorer

**Build it from `compiler/interpreter`,** which already steps threads over MIR one statement at a
time, with atomics, futexes and deadlock detection. It needs four changes:
1. **Enumerated choices.** `Choices` (`src/choices.rt`) becomes an oracle that replays a recorded
   choice vector and enumerates the next choice. The explorer keeps a canonical key,
   parent and step choices per state. It restores a cached ancestor and replays
   from there. Counterexamples replay from the start.
2. **Canonical state equality.** The explorer compares complete keys after hashing.
   An ID denotes one immutable sequence of words. Blocks have structural names and
   memory retains the sorted block IDs, including their multiplicity. See the
   [component storage and proof obligations](explorer.md#mir-component-storage).
3. **Coarse interleaving.**
   - A step runs one thread to its next visible operation: an atomic access, a fence, a futex
     wait or wake, or a spawn, `N* V`. Native MIR has no proven left movers (a futex wake and a
     release store are not), so the prototype's `(R | N) L*` folding doesn't carry over.
   - `--fine` also splits at every plain access, and the two modes must agree.
   - `--opaque CRATE,...` takes a crate's operations, such as the allocator's, as part of the
     step around them; without it the runtime's own atomics multiply the states.
   - A call into `std::danger` (a mailbox, a `lock` block, a gate) is one visible operation, so
     the locks and futexes inside it add no interleavings.
4. **Predicates as MIR functions.**
   - Invariants, transitions, property bodies, refinement maps, spec actions and monitors compile
     to ordinary Rattle functions over a generated view of the state.
   - The explorer calls them through the interpreter, so a predicate is compiled by the same
     compiler as the code it judges.

Fairness, liveness lassos, refinement checking and the `--spec` explorer have all moved over from
`danger-rt/src/check.rs` into the fork: weak fairness, `~>` lassos and `eventually always`
(`--leads-to P,Q`, `--eventually-always P`, `--fair PROC,...`), strong fairness
(`--strong PROC,...`), daemons (`--daemon PROC,...`), refinement over both plain data and
heap-allocated collections via `std::danger_aux::SpecImage` / `SpecCodec`
(`--refines MAP,INIT,NEXT`), standalone TLA+ `--spec` exploration via `std::danger_aux::SpecCell`
(`--feature <crate>/danger_spec_<NAME>`), and P-style monitors with `hot` states, `entry` blocks,
and multiple monitors observing one event type.

**Explorer performance:** the fork's explorer folds runtime internals (`heap`, `global`, `alloc`,
`std::sync::arc`, `std::sync::once_lock`, `std::danger_aux`, `std::sync::mutex`, `os::lock`) as
`--opaque`, takes the latest write inside opaque/runtime calls so mutex spin-loops
(`os::lock::word::barge`) do not branch exponentially under weak memory, runs Danger startup
spawning and post-`finish` thread teardown atomically, keeps model `until` spin-waits stateless,
and runs standalone TLA+ spec actions as single atomic steps via `SpecCell`.

**Where it stands:** [explorer.md](explorer.md) has what `rattle interpret --explore` does, its
proof obligations, its runs on native programs and the prototype's examples, and its speed.

- **Gate:**
- `rattle test` on every ported example reproduces every verdict in its `expect` lines, in both
  atomicity modes.
- On the slow Paxos pass, the state count is within 10% of the prototype's.

### F4: mixed `.rs` + `.dg` inside a single Cargo project

Let a Rust team adopt Danger **one module at a time** inside an existing Cargo package: keep the
whole project compiling and running while getting `danger check` (exhaustive interleaving and
property checking) and `antt` verdicts on the `.dg` modules right away.

**Why this comes immediately after F3:** almost every piece already exists separately (`danger build
<Cargo.toml>` compiles multi-crate Rust packages, F2 lowers `.dg` to MIR, F3 explores MIR, and
`--hosted` / `rattle shims` already links Rattle crates with `rustc` crates). This milestone connects
them into one workflow.

**Dependencies (must be ready first):**
1. **Multi-module `.dg` lowering (lift F2's single-file limit):** allow a `.dg` module (`mod foo;`
   finding `foo.dg` alongside `.rs` files) without requiring it to own `main`, scoping generated
   `shared` state, mailboxes, and `aux` hooks to the module or library crate rather than assuming one
   whole-program file.
2. **Cargo discovery for `.dg` + `.rs`:** `danger build <Cargo.toml>` and `danger check <Cargo.toml>`
   recognize `.dg` modules inside a Cargo package (and workspace member crates) and lower them
   through the fork together with the surrounding `.rs` modules.
3. **Explorer speed & module-scoped entry (from F3):** `danger check <Cargo.toml> [--module NAME]`
   runs the MIR explorer on a `.dg` module's `model` / `proc` / `invariant` / `property` items
   without needing to execute unrelated `.rs` application startup, treating outside crates as
   `--opaque` where appropriate.
4. **Per-crate / boundary verdicts:** allow `antt` verification on converted `.dg` crates/modules
   while the remaining unconverted `.rs` crates still build unproved (or via `rustc` + `rattle shims`
   / `--hosted` boundaries), with clear reporting of which crates are proved vs. unproved.

**Status (implemented and gate-verified):**
- **Multi-module `.dg` in the fork (`driver/src/modules*`, `expand/src/danger/`):** `mod foo;` in
  any `.rs` or `.dg` file loads `foo.dg` or `foo/mod.dg`. Submodule `.dg` files keep `pub fn`
  signatures untouched (fetching `__DgGlobals` via `OnceLock` `__dg_globals()`), emit
  `pub fn __dg_run()` / `pub fn __dg_model_main()` instead of `fn main()`, and carry their full
  module path (`crate::sub::...`) into explorer options.
- **Mixed Cargo CLI (`crates/dangerc/src/cargo/`, `scripts/cargo-check.sh`):**
  `danger build/run/check/test <Cargo.toml>` support mixed `.rs` + `.dg` packages, including
  `--module`, `--spec`, `--variant`, `--fine`, and `--target aarch64` (`--backend llvm`).
  Verified end-to-end on `examples/mixed_cargo` (3/3 checks pass + native x86-64 release binary).
- **F4 Gate on `gzippy` (`src/infra/reorder_window.dg`):** ported `gzippy`'s bounded
  reorder-window scheduler protocol into `src/infra/reorder_window.dg` wired directly into
  `src/infra/scheduler.rs`. Exhaustively verified all 5 checks with zero preemption cap
  (`pass`: 48,059 states PASS; `inject_write_error`: 25,556 states PASS; `no_window_wait`:
  `no_slot_race` violated in 140 states / 0.18s; `skip_cancel_on_error`: P-monitor `SlotLifecycle`
  liveness violated in 20,341 states / 17.0s; `--spec ReorderWindow`: 4,297 states / 1.99s PASS),
  built the full mixed `.rs` + `.dg` `gzippy` binary via `mir-llvm`, passed 182/182 identical
  decode cases on `m1-gate.sh` at both `-p1` and `-p16`, and matched pre-`.dg` LLVM release speed
  on 203 MiB `silesia.tar` (`c1`: 0.536s vs 0.538s; `d4`: 0.212s vs 0.223s — zero release
  overhead from `aux`, `spec`, `refines`, and `monitor`).

### F5: queries

- **The query:** `DangerModel(ItemId)` reads `Key::Mir` and produces the explorer's step table.
- **Where it lives:** in `driver/src/query.rt`, with its specs in
  `driver/specs/{Keys,Ranks,Inputs,SameKeys}.antt`.
- **Effect:** editing a predicate rebuilds only the predicate, and editing one process rebuilds
  only its step table.

### Incremental builds

`rattle build --incremental` has to give what a build from nothing gives, and it changes three things
for that to take 10 to 50 ms in a package of 100,000 lines:

- **Computed values are kept** (`driver/src/evaluate/remembered.rt`). A constant or a static that took
  many steps to compute is kept with the MIR that it leads to. A later round that has the same MIR
  takes the value. Nothing tracks which edits matter: the comparison itself decides.
- **More edits are made in place** (`resolve/src/update.rt`). An edit of the statements around the
  items in a function's body only moves those items, and an edit of such an item's own body changes
  nothing else. The crate resolves again if an edit changes such an item's header, the blocks around it,
  or a variable that could hide a name from it.
- **A new value reaches only what computed with it** (`driver/src/constants/again.rt`). An edit of a
  constant, a static or a `const fn` computes the constants again, but resolves nothing. Those whose
  values differ from before mark the bodies that noted them. The crate resolves again if a header may
  have read the constant, as the length in `[u8; SIZE]` does.
- **An added item or import is resolved alone** (`resolve/src/update/added.rt`), whatever else its file
  has, if every name that it brings is new there. A new constant is then computed with the others, and
  what a new type derives, such as `Debug`, is expanded and resolved with it. The crate resolves again for
  a glob import, or a new static or `const fn`.
- **A changed type or impl is resolved without the rest of its file** (`resolve/src/update/replaced.rt`),
  whatever that has. What the type derived goes with it, and so do the later impls with the header of a
  new one, which are numbered in order, and the items whose headers rely on a changed one. The crate
  resolves again if an item in another file does.
- **A type, alias, constant, trait or `pub use` may go, or get another name, in place**
  (`resolve/src/update/gone.rt`). Whatever depends on one has to name it, or an item of its file that does.
  So the driver looks for the name in every text of the crate, and the item or non-trait `pub use` goes
  (with its impls, trait methods, and associated constants, dropping removed constants from `Computing`) if
  none has it. An expansion's text has no space between its words, so there any place with those letters
  counts. Where other files use the item or `pub use` under its new name, that is added first, and the old
  one goes after they have changed.
- **A file's imports change with what uses them** (`imports_of` in `replaced.rt`). The changed items may be
  in up to four places, and what is between them stays as it is. Only the file sees a private import, so the
  driver looks for its names in the file's text and in what its own macros wrote; for a `pub use`, it checks
  every text in the crate. The crate resolves again for a trait `pub use`, a glob import, or a file with an
  out-of-line or macro-written module.
- **A trait may change its methods in place** (`has_no_other_reader` in `resolve/src/update/difference.rt`).
  A header elsewhere takes only a trait's parts and bounds from it, and those have to stay. The exceptions
  read the methods too: a derived impl, one for a type with no size, one that has an associated type in its
  header, and the twins of a `?Sized` one. The crate resolves again if one of those isn't in the edit.
- **An edit that adds items and changes others is made in steps** (`driver/src/scope/steps.rt`). Each
  step is an edit of its own: first the old text with the new items in it, then with the types that have
  changed, and then the rest. If a step can't be made in place, the whole edit is tried at once.
- **A search for a type's own member reads that type's** (`resolve/src/definitions/crowded.rt`). A new
  `new` or `get` reaches the calls on its own type, and not each call of that name.
- **A trait's member that only moves is still found by its name** (`resolve/src/update/changes.rt`,
  `push_version`). A new method before it reaches who reads the trait, and not each call of that name.
- **A file with constants is resolved alone** (`resolve/src/resolver/file.rt`, `keep_values`). An added
  import, type or impl, or a new field, resolves its file and no other, and each constant keeps its value.
  The crate resolves again if a constant read something that changed, if a header in the file has a
  computed number, or if the file has a `macro_rules!` or an item in a body.

To check a change to any of these, run the driver's own tests, which take about 10 s without Bazel:
`rattle/rattle/dev/unit_tests.py COMPILER compiler/driver/tests`. Then build `compiler/driver/tests/random_edits` and the program that
`tests/generate` writes. It edits three crates at random and compares each rebuild with a clean one.
`crates/dangerc/tests/incremental.rs` covers the same through `danger build`, and
`crates/dangerc/tests/edit_speed.rs` holds edits of large packages to 100 ms.

### F6: proofs

**What the existing proofs already cover:**
- Rattle proves the parser, the engine and the safety of the interpreter.
- It does not prove that the interpreter agrees with `logic/semantics`, so the explorer starts
  where the interpreter is: safe, but its agreement with the semantics is tested, not proved.

**What to prove, in order:**
1. The reduction theorem over `logic/semantics/machine`: coarse steps preserve the reachable
   states visible at interleaving points.
2. Fairness transfer, against `machine/src/Fairness.antt`.
3. The explorer's step function agrees with `Denotation.antt` on Danger's subset.

#### Process termination and file mappings

The [thread refinement proofs](../rattle/rattle/compiler/backend/refinement/threads/src/Proofs)
separate a call to `exit_group` from termination by a signal. A single exit
argument alone cannot identify the call. `Stubs.DoesRow` requires its name
and `Steps.Services` carries that fact to `has_exited`. `Endless.Extend.shown_by`
and [`shows_means`](../rattle/rattle/compiler/backend/refinement/behavior/src/Proofs/Behavior.antt)
also cover a signal and a process that continues after the signal.

For file mappings, `Endless.Growth.perform_grows` preserves the lower bound on
the history length and `Steps.Mir.perform_keeps` checks the trace and sleepers.
`Sharing.Halves.first_half` accounts for the access and writability checks
before a remap. Check these AnTT modules from `rattle/rattle` with
`bazel build //compiler:front_logic`. This target checks the model. It
does not certify the native code of an application such as gzippy.

## What stays in the prototype repo

[JackDanger/danger](https://github.com/JackDanger/danger) stays the reference:
- **Examples:** it keeps the examples and their `expect` lines, which are the fork's acceptance
  tests.
- **Design:** it keeps the design documents.
- **The prototype compiler:** it stays the oracle that F2 and F3 are compared against. It is
  retired when the fork passes both gates.
