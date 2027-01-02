# Unwinding

The MIR interpreter, the LLVM backend, and Rattle's native x86-64 and ARM64
backends (`rattle`, `rattle-o3`, and `danger fast`) support unwinding for
programs that ask for it. Other programs abort on panic without running
destructors ([syntax-v3.md](syntax-v3.md), S8).

## Ask for unwinding

Add this to the `Cargo.toml` of the package you build. Cargo ignores it, so
the package still builds with `cargo build`.

```toml
[package.metadata.danger]
panic = "unwind"
```

`danger build` then compiles every crate of the program to unwind.
`catch_unwind` returns `Err`, `join` returns a panicked thread's `Err`, a
`Mutex` is poisoned, and destructors run on the way, as in a Cargo build.
A panic that nothing catches exits with status 101.

A standalone `.rs`, `.rt` or `.dg` file says `#![panic(unwind)]` on its
first lines. rustc refuses that attribute. In a Cargo package it covers
only the crate that says it, and a panic that reaches another crate's
frame aborts.

- **All native backends unwind on x86-64 Linux, aarch64 Linux, and arm64
  macOS.** `rattle` (`--baseline`, dev, and `--incremental`), `rattle-o3`,
  `danger fast`, and `llvm` all unwind. Linking native C libraries with
  unwinding (`--image` / `native-links.txt`) still uses `--backend llvm`.
  The model checker needs no unwinding: `danger check` reports a fault of the
  model without unwinding, so Rattle compiles the checker, `rattle-o3`
  included.
- **Verdicts cover strict `#![panic(unwind)]` on Rattle's native backends,**
  backed by `proofs/src/NativeUnwind.antt` and strict barrier rules.
  `panic = "unwind"` (`--unwind-as-rust`) and `--backend llvm --verdict`
  remain unproved; pass `--unproved` for those.
- **A program that links native libraries** unwinds with the C library's own
  unwinder, from `libgcc_s`. A panic that reaches an `extern "C"` function
  aborts, as in Rust.
- **The payload is Rust's,** a `&'static str` when the text has no
  arguments and else a `String`. A panic of the library's core, such as
  `unwrap()` on `None` or an overflow, always carries a `String`, where
  Rust's is a `&'static str` for a fixed text. It runs the panic hook.
- **Your crates' `unsafe` code unwinds,** with the setting in `Cargo.toml`,
  and with `--backend llvm` so do `async` functions. On Rattle's native
  backends a panic in an `async` function aborts. rustc makes the same demand
  of `unsafe` code: any call in it may unwind. With `#![panic(unwind)]` alone, a function with
  `unsafe` aborts the panic instead.
- **Some of the standard library still aborts,** where a callback runs while
  the library's own `unsafe` code has a structure open: some `sort_by` calls,
  `Vec::clone`, `dedup_by_key`, `array::from_fn`, the `Ord` of a key in a
  `BTreeMap` or `BinaryHeap`, the initializer of a `thread_local!`, the body
  of `thread::scope` (not its threads), and a `Drop` that panics inside a
  `Vec`, `Box` or `Arc`. After the panic's message the program prints `fatal
  runtime error: the panic reached a function that it can't unwind through,
  aborting`.
- **Without the setting,** Danger warns when the workspace's own code calls
  `catch_unwind` or looks at the result of a thread's `join`. It does not
  report dependencies, so check for it if you use a server framework that
  catches panics in handlers. `panic = "abort"` in the table above, or in
  Cargo's profile, turns the warning off.
- **The LLVM backend needs an archiver,** `llvm-ar-19`, `llvm-ar` or `ar`. To
  build for AArch64 on x86-64 it also needs that target's C headers
  (`sudo apt install libc6-dev-arm64-cross`).

## Try the two models

Use a matching compiler and library from this checkout. Run
`danger doctor --backend rattle` to inspect the selected toolchain.

```sh
danger test examples/unwind_linear.dg --explorer mir
danger test examples/unwind_worker.dg --explorer mir
danger check examples/unwind_worker.dg --explorer mir --variant torn
```

The last command prints the schedule that violates `balanced` and exits
with status 1. A case that expects a violation matches when it occurs. A
case that expects `pass` ends `REFUSED`, as [no pass of the MIR explorer
stands for unwinding yet](explorer.md#passes-the-mir-explorer-cannot-give).
Add `--fine` to explore the second atomicity mode. From the repository root,
`scripts/verify.sh --mir-unwind` runs the full suite with both modes for
the two unwind files, and so reports those cases as failed. Without that
option the local checker defers them.

Compiler paths are relative to [`rattle/rattle/`](../rattle/rattle/).
Paths beginning with `docs/`, `proofs/`, `examples/`, `crates/` or `bench/`
are relative to the repository root.

Each claim below is marked by how it is known:

- **read**: read in the code at the path given.
- **checked**: a fact about LLVM, lld, libunwind or the fork that
  `tools/mir-llvm/tests/unwind/facts.sh` runs, on x86-64 natively and on AArch64 under
  `qemu-aarch64` (milestone U0).
- **to prove**: a soundness claim with a named proof to add to `proofs/`.

## The decisions

| # | Question | Decision |
|---|---|---|
| 1 | Where cleanup paths come from | The front end writes them as ordinary MIR: a check after each call that may unwind, guarding a tail of drops. No new statement. A few library functions with known ids give the checks their meaning. `mir-llvm` turns each check into an `invoke` and a landing pad; Rattle's native backends lower them directly to landing pads and sorted `RT_UNWIND_TABLES`. |
| 2 | Linear values | A call site with a live linear value is a barrier. A panic whose search reaches a barrier aborts at the panic point, before any destructor runs. |
| 3 | Runtime | On LLVM, LLVM's libunwind is linked statically, with Danger's own personality function in C (a program that links native libraries takes `libgcc_s` in its place). On Rattle's native backends, a built-in two-phase unwinder walks compact sorted `RT_UNWIND_TABLES` in read-only memory (`proofs/src/NativeUnwind.antt`). Exception objects come from a per-thread pool. |
| 4 | Library | Safe library code, with no `unsafe` and no write to an invariant-carrying field, may be unwound through, decided by the compiler. Library code with `unsafe` is a barrier until a proof goal for it checks. No function is ever cleared by audit. A Rust crate's own `unsafe` code passes a panic on when `Cargo.toml` asks ("Rust crates that unwind as rustc's"). The Rust dialect's `Mutex` poisons as Rust's does, and `join` returns `Err`. |
| 5 | Mixing | An abort crate's frames are barriers. Library functions are compiled once per caller mode, so an abort crate's code does not change. `extern "C"` is a barrier both ways. `"C-unwind"` is refused until the C ABI path exists. |
| 6 | Model | A panic is local control flow, not a transition. A caught panic is ordinary behavior. A panic that reaches a barrier or a thread's root is a violation, as now. |
| 7 | Speed | A program with no unwind crate gets byte-identical LLVM IR. An unwind crate pays what `rustc -O` pays: tables, cold code, and the poison check. |
| 8 | Verdicts | An unwind verdict names the second meaning, its reference (the MIR interpreter), and whether a caught panic was reachable. With none reachable, it is a verdict about the abort meaning too. |

## The setting

**A build has one panic setting,** `--panic abort` (the default) or `--panic unwind`, given to
every crate of the program, as `rustc -C panic=..` is. Bazel's switch
`--//bazel:panic_unwind=true` passes it to every crate, the way `library_debug_assertions`
reaches the library's. A build without it compiles today's library, byte for byte.

**A crate's mode** says whether its frames may be unwound through:

| Mode | Written | Meaning |
|---|---|---|
| abort | nothing | A panic aborts. Unwinding never passes this crate's frames: each of its calls is a barrier. |
| unwind | `#![panic(unwind)]`, in any root, `.rs` too | A panic unwinds, and this crate's frames run their cleanup, except at barriers. |
| library | a crate of `--library-crates`, in an unwind build | As unwind, with no attribute. |

No crate unwinds unless it says so, a `.rs` root included, so that a program's meaning never
changes because a build switch flipped. `rustc` refuses the attribute, so a comparison with
`rustc` strips the line, and the `.dg` emitter writes it for the Rattle native and LLVM backends, and only when
the `.dg` program asks.

- **`cfg(panic = "unwind")` and `cfg(panic = "abort")`** hold as the build's setting says. A `.rt`
  file accepts them on an item, beside `test`, and nowhere else
  (`compiler/syntax/expand/src/conditions.rt`). The library uses them on the few functions that
  differ: the panic report, `end_in_panic`, `catch_unwind`, `resume_unwind`, `panic_any`, the hook,
  and the module `core::panicking::unwind`, which exists only in an unwind build. Proofs see the
  items of the build's setting, so the library is proved once per setting, as it is once per
  `debug_assertions`.
- **Where the attribute is read.** `#![panic(unwind)]` is a crate option beside `targets`
  (`compiler/resolve/src/collect/options.rt`). Resolution refuses the attribute
  in an abort build. The MIR explorer selects `--panic unwind` automatically for
  a standalone `.dg` model with this attribute. A mode change resolves the crate again.
- **One setting per program.** The interface records `--panic` (`Contents.unwinds`,
  `specs/Formats/InterfaceContents.antt`), and a crate refuses a dependency built with the other
  setting: "a dependency was built with the other `--panic` setting". The driver's cache key
  (`options_of`) includes it.
- **How `danger build` sets it.** The manifest setting passes `--panic unwind` and `--unwind-as-rust` for the program and its
  library, and writes the attribute into every crate's staged root. The attribute alone passes
  `--panic unwind` and leaves the other crates as barriers.
- **Rattle's native backends implement `--panic unwind`.** `build`, `object`,
  `link`, `arm64-link`, and `verdict` accept `--panic unwind` on x86-64 Linux,
  aarch64 Linux, and arm64 macOS. `verdict` enforces strict barriers (refusing
  `--unwind-as-rust` and `--image`). Hosted x86-64 `--image` links with
  `--panic unwind` fail closed and direct callers to `--backend llvm`.
  Note that coroutine `Role::LeavesPoll` sites unwind under LLVM but collapse to barriers (aborting on panic) across all Rattle native backends (x86-64 quick/baseline/optimizing and ARM64). In multi-crate mixed-mode builds compiled into one object (`rattle build`/`fresh`), abort-crate `Known::Attempt` callers are tracked in `abort_fns` and stay barriers; whole-program `rattle object --whole-program` (`bodies.rt`) still collapses per-crate unwind flags across the merged unit.
- **Barriers are decided by `mir-llvm` and Rattle's native backends from the compiler's facts in the `.unwind` file** ("Where
  barriers come from", section 2), never from MIR alone. The library is
  compiled once per setting, so an instance's key does not change.

## 1. Where cleanup paths come from

### What the code rules out

**A new MIR statement, such as `Cleanup(protected, on_unwind)`, is ruled out by three facts.**

- 331 files under `compiler/backend` name `Statement::` variants (**read**: `grep -rl`). Their
  exhaustive matches would need a new arm, and [rattle-fork.md](rattle-fork.md) principle 1 minimizes
  backend diffs to gated opt-in paths.
- `compiler/mir/src/body.rt` proves its packed form against `Rattle.mir.specs.Internal.Shapes`
  and gives each statement a meaning in `RattleLanguage.Syntax` (**read**: the `ghost` imports and
  the `ensures` clauses of `BodyBuf`). A new variant changes the trusted semantics that the
  backend theorem is about.
- Lexical nesting cannot express the cleanup. The set of values to drop changes when a value is
  moved inside a nested branch. A nested form then needs either a copy of the outer cleanup or a
  drop flag written on the non-panic path. Rust's own MIR builder uses a tree of drops for this
  reason, not nesting.

**Cleanup computed by `mir-llvm` is ruled out by what MIR no longer knows.**

- `Operand` is `Copy(Local)`, `Constant` or `WideConstant` (**read**:
  `compiler/mir/src/rvalue.rt`). MIR does not distinguish a move from a copy, so a backend
  cannot tell a full local from an emptied one.
- Which parts of a variable are full at each point is computed by `Flow` over the elaborator's
  draft (**read**: `compiler/elaborate/src/drops/moves.rt`, `Fullness::{Empty, Full, Either}`),
  with variables split wherever a part is moved. None of it survives lowering.
- `mir::Impl` has a trait id and no implementing type (**read**: `compiler/mir/src/item.rt`). A
  backend cannot find the `Drop` witness for a type that no bound names.

### What the code already has

The elaborator already writes what an early exit releases, as lists that share their ends.

- `compiler/elaborate/src/draft/tails.rt` (**read**): "What each exit releases on its way, as
  lists that share their ends. So a draft doesn't grow with its exits times its variables."
- `compiler/elaborate/src/draft/sharing.rt` (**read**) writes a shared tail once, at the end of
  its scope, and exits jump into it. "What is full at only some of those exits then gets a flag,
  as at any other join."
- `Statement::Await(Await, Body)` in `compiler/body/src/statement.rt` (**read**) carries "what
  runs if the coroutine is dropped here", and the borrow checker walks that body
  (`compiler/borrowck/src/{moves,walk}.rt`, `suspend`).

A call that unwinds is one more exit. Its target is outside the function.

### The form

In a function elaborated with `--panic unwind`, every call that is not an intrinsic and has
something to clean up is followed by a check:

```
Call(dest, f, args)
Call(u, core::panicking::unwind::unwound, [])
Cond(Copy(u), tail, [])
```

`tail` is ordinary MIR. It drops what is full, in reverse declaration order, through the shared
tails that `sharing.rt` writes, and ends in a call to `core::panicking::unwind::resume`.

`attempt` is generic and calls `f` itself, so no frame with a raw pointer stands between the
catch and the caller's code: such a frame would be a barrier ("Where barriers come from").
`raise` takes raw parts, and the safe library function that makes them returns before `raise` is
called, so the frame that calls `raise` passes the test.

The functions live in a new file, `library/core/src/panicking/unwind.rt`. Each has a body
that gives the abort meaning, so the MIR is well formed and means something under the unchanged
semantics:

| Function | Body (the abort meaning) | Unwind meaning |
|---|---|---|
| `raise(data: *mut u8, table: *const u8) -> !` | the `abort` intrinsic | start unwinding with this payload, the parts of a `Box<dyn Any + Drop + Send>` |
| `unwound() -> bool` | `false` | whether the call just before it unwound |
| `resume() -> !` | the `abort` intrinsic | go on unwinding out of this function |
| `attempt<F: FnOnce()>(f: F) -> bool` | `f(); false` | the one call in its body becomes an `invoke` whose pad catches and returns `true` |
| `caught() -> (*mut u8, *const u8)` | two null pointers | take the parts of the payload of the panic just caught |
| `unwinding() -> bool` | `false` | whether this thread has a panic in flight |

The rules for the form:

- **A check is legal only directly after a `Call` and directly before its `Cond`,** whose second
  body is empty. `mir-llvm` and the interpreter refuse any other use of `unwound`.
- **The destination is not written when the call unwinds.** The elaborator computes the tail with
  the destination empty and the moved arguments empty.
- **A call with no check passes unwinding through,** in a function of an unwind crate or the library.
  The elaborator leaves the check out only when nothing is full at the call. It never decides
  that a callee cannot unwind: a generic callee is known only after monomorphization, and a
  second guess there that disagreed with `mir-llvm`'s would leave a full value with no tail.
- **Barriers are not written in the MIR** ("Where barriers come from"). A barrier is a filter pad
  that `mir-llvm` gives a call, and it takes priority over a check at the same call.
- **Every call inside a tail is a barrier.** A panic that escapes a destructor during cleanup
  aborts, as in Rust. `mir-llvm` and the interpreter apply this by position, so the elaborator
  writes no check inside a tail.
- **An assignment that drops the old value** (`Replace` in the typed body) has a tail on its drop
  call that writes the new value and then goes on. Otherwise the caller's cleanup would drop the
  old value a second time.
- **A part that is `Either` at a checked call gets a drop flag,** by the code that gives one to
  any release at a join (`Plan::mark_drops`, `needs_flag`). A flag that only a tail reads is the
  one thing the unwind elaboration adds to the non-panic path. Section 7 gives its cost.

**No type in `compiler/mir` or `compiler/body` changes.** At the typed-body level the check is an
existing `Call` and `Branch`, so the borrow checker sees the tail as a branch that ends in a call
to a function returning `!`. It accepts a live linear value on such a branch, and refuses the
same value lost by a `return` (**checked**: `fork/linear_on_diverging_branch.rt` and
`fork/linear_lost_on_return.rt` beside `facts.sh`).

### The reference meaning

The unwind meaning of that MIR is defined on the MIR interpreter (`compiler/interpreter`), with
one addition to a thread's state: the panic in flight, if any.

1. **`raise` searches first.** It walks the thread's frames from the innermost. Each frame is
   waiting at a call. At each frame it tests, in this order:
   - a frame at a barrier site, or any frame of an abort-mode function, including an abort-mode
     `attempt`: the thread executes `Abort(UserAbort)` at the panic point, and nothing else runs;
   - a frame of an unwind-mode `attempt`: the panic will be caught there.

   The order matters: an abort crate's `catch_unwind` around an unwind crate's function must
   abort, as the tables do (`Landing.antt`, `tables_agree_with_checked_returns`).
   If the search runs off the stack, it also aborts.
2. **Then it unwinds by checked returns.** Each frame returns without writing its destination.
   In the caller, a following `unwound` gives `true` and the tail runs. With no check, the caller
   returns too.
3. **`resume` continues step 2** from the frame it is in.
4. **`attempt` stops it** and returns `true`. `caught` then gives the payload.

Searching first is what makes a panic that cannot be caught behave exactly as it does today: it
aborts where it was raised, with no destructor run, no lock released and no message sent.

**The interpreter is the oracle for the second meaning.** `differential.sh` compares it with the
LLVM build on both targets, as it does for the first meaning.

**To prove**, in `proofs/src/Landing.antt`:

- `tables_agree_with_checked_returns`: on an abstract machine of frames, searching and then
  running each frame's tail up to the catching frame (what the tables do) reaches the same state
  and emits the same events as the reference meaning above.
- `runs_agree_before_the_first_raise`: a run under the unwind meaning and a run under the abort
  meaning of the same function, with `unwound` read as `false` in the second, are equal up to the
  first `raise`. Drop flags are written and never read on that prefix.
- `a_tail_drops_each_full_part_once`: after a tail runs, each part that was full at the call has
  been dropped exactly once, and no part that was empty has been dropped.

**Proved, for gaps a critical review found in the model** (it gave each site a filter or an
entry with no pad, and one machine frame per source frame), in `proofs/src/CallSites.antt`:

- `tables_agree_with_three_entries`: `tables_agree_with_checked_returns` with each site's entry
  one of three kinds: a pad (cleanup, catch or filter), an entry with no pad (the personality
  continues), and no entry (the personality aborts, in either phase). Each call site carries
  whether its callee can raise and whether LLVM inferred it `nounwind`; a `nounwind` site has no
  entry. Premise: on the stack of a raise every callee raises, and no site is `nounwind` whose
  callee can raise. The premise is needed: one wrong `nounwind` below an `attempt` aborts a panic
  the reference meaning catches (`a_wrong_nounwind_is_caught_by_the_reference`,
  `a_wrong_nounwind_aborts_in_the_tables`). That premise is what LLVM's inference must keep,
  since no definition is `nounwind` by hand, and the inferred attribute is trusted, as LLVM is.
- `inlined_chains_agree`: inlining frame `g`, at a site whose action chain is `c₁`, into frame
  `f` at a site whose chain is `c₂` gives one machine frame whose chain is `c₁` followed by `c₂`,
  cut after the first filter, and whose `resume` in `g`'s pad becomes a jump to `f`'s pad.
  The personality's search over that one frame, and its cleanup phase, give the outcome,
  events and popped frames of searching and unwinding `g` and then `f` as two frames. The lemma
  takes each machine frame as a chain of any number of source frames, so it covers repeated
  inlining, and the stack of source frames is the machine stack flattened. A catch clause
  matches every panic, as `catch ptr null` does. With it, the three lemmas above hold of the
  optimized program, given that LLVM's inliner builds chains that way (**checked** for the
  barrier-under-catch shape by `facts.sh`, which also runs the executed cases after `opt -O3`;
  the model gives that shape the filter alone as its chain, as LLVM does,
  `a_barrier_inlined_under_a_catch_keeps_only_the_filter`).

**A test, not a proof:** erasing the checks from a function's unwind MIR, with its unread flags,
gives its abort MIR. `mir-llvm erase` does the erasure and `cmp` checks it, for every function of
every library crate. This ties the proofs, which are checked on the abort elaboration, to the
MIR that runs.

### What `mir-llvm` does

Paths under `tools/mir-llvm/`.

- **Recognizing the form** (`src/emit.rs`, where `Statement::Call` is emitted). A `Call` followed
  by a check becomes `invoke .. to label %next unwind label %pad`. The pad is
  `landingpad { ptr, i32 } cleanup`, stores the pair in the function's one exception slot, and
  branches to the tail's code. The item ids are matched as the emitter already matches
  `core::sync::atomic::fence` ([llvm-backend.md](llvm-backend.md), "Fences as swaps").
- **`resume`** loads the slot and is the `resume` instruction.
- **A barrier** is a pad with `filter [0 x ptr] zeroinitializer`, followed by
  `call void @rattle_user_abort()`. The personality function aborts when it meets the filter, so
  the pad's code is never reached. It exists so that inlining cannot lose the barrier.
- **`attempt`** is replaced by an `invoke` of `run` whose pad is `catch ptr null`. The pad calls
  `@rattle_caught` and returns `true`.
- **`raise`** is `call void @rattle_raise()`, then `unreachable`.
- **No definition in an unwind program is `nounwind`.** LLVM's function-attribute pass infers it
  from the IR, which is sound by construction. A hand-computed fixpoint is not: a callee it missed,
  such as a closure that reaches `attempt` as a data pointer, would make an instance `nounwind`
  that can unwind. SimplifyCFG would then turn a barrier `invoke` of it into a `call` and delete
  the filter, and once inlined, the callee's own calls would pass a panic through the barrier's
  frame, popping a linear value. `@rattle_raise` is declared with no `nounwind`, `willreturn` or
  memory attribute, so nothing can infer that a call to it does not unwind. The runtime's own
  routines that cannot unwind (`@rattle_user_abort`, `@rattle_resource_abort`, `@rattle_caught`)
  are declared `nounwind` once per module, so an abort in a pad is never turned into an `invoke`
  by inlining (**checked**).
- **In an abort-flavor instance of an unwind program, every call is a barrier `invoke`,** except
  to those runtime routines. LLVM turns one back into a `call` only where it proved the callee
  cannot unwind. These add table entries and cold pads, and no instruction on the path taken.
- **The dispatchers and table shims** that `mir-llvm` writes have no personality. The unwinder
  passes through such a frame, which is right: a shim holds nothing, and the barrier, if any, is
  in the frame that called it.
- **Every function of an unwind program has `uwtable(sync)` and `personality ptr
  @rattle_personality`.** A program with no unwind crate gets neither.

## 2. Linear types

**The rule: a call site where a linear value is live is a barrier.** A part is linear when it is
full or `Either` at the call, has no `Drop` witness and is not `Copy`. `mir-llvm` makes the barrier
from the compiler's facts ("Where barriers come from").

**Why abort and not leak.** Rattle's GUIDE says linearity does not rule out leaks, through a
static or an `Rc` cycle. Those leaks keep the value alive. Unwinding pops the frame the value
lived in, and library types use linearity to protect exactly that: `JoinHandle` holds a `Claim`
and is declared `unsafe impl Owns` (**read**: `library/std/src/thread.rt`). A scoped handle that
is dropped on the floor while its frame is popped leaves a running thread with borrows into a
dead frame. So a leak by unwinding can break memory safety where a leak into a static cannot.
**To prove** that the barrier is enough: `a_linear_value_is_never_popped`, in `Landing.antt`: in
the reference meaning, no frame holding a full linear part is ever popped by unwinding.

**What each rule breaks:**

| Rule | Programs it breaks |
|---|---|
| Abort at the frame (chosen) | None at compile time. At run time, a `catch_unwind` does not save a panic raised under a frame that holds a linear value: a handler holding a linear message from `receive` (S4), a function holding a linear guard of a leveled `Mutex`, a scoped join handle. Those die as they do today. |
| Refuse at compile time any call that may unwind while a linear value is live | Most generic code, because a type parameter is linear unless bounded by `Drop`. `HashMap::insert` holds `k` and `v` across the call to the hasher. Every `receive` arm on a linear message that calls anything not proved `#[never_panics]`. An unproved crate has no way to show a callee cannot panic, so it could hold no linear value across any call. |
| Leak the value and go on | No program fails. It is unsound, by the argument above. |

`danger check` reports each barrier a panic can reach, within its bounds (section 6). That gives
the compile-time rule's information without its refusals.

**Generic code.** A value whose type is a bare parameter `T`, with no `Drop` bound in scope, has
no witness to drop it with. `mir-llvm` monomorphizes, so each instance knows `T`:

- If the concrete type is linear, the site is a barrier.
- If it can be dropped, the value is **leaked**, and unwinding goes on. Rust would drop it.

`mir-llvm` cannot tell which from MIR (section 1). So `rattle mir --panic unwind` writes a small
file beside each crate's `.rtm`, `OUTPUT.unwind` (`.rtm.unwind`, `.rtb.unwind`, `.theorem.unwind`):

- the crate's mode;
- the checksum of the `.rtm` it belongs to;
- for each type definition, whether a value can be dropped: always, never, or when the listed
  type parameters can be. A written `impl<T: Drop> Drop for Vec<T>` gives "when parameter 0 can
  be". An impl with any bound other than `Drop` gives "never".

Until U5, a function whose typed body must move a bare `T` is a barrier function, so no such
value is leaked or popped. U5 decides it per instance: the `OUTPUT.unwind` file then also lists each
type definition's droppability, and a site is a barrier only where the concrete type is linear.

**The cost of the leak rule:** a caught panic under library generic code leaks what that code
held, such as the half-built `Vec` in `collect`. That is safe, and it is a memory leak per caught
panic that Rust does not have. Code in the Rust dialect is not affected where the dialect gives
its type parameters a `Drop` bound. It does: a dialect function drops a bare `T`, and the same
function in Rattle is refused (**checked**: `fork/dialect_parameter_drops.rs` and
`fork/rattle_parameter_is_linear.rt`; the rule is `implicit_drop` in `tests/dialect/README.md`). Milestone U10
closes the leak by passing a hidden `Drop` witness for each type parameter in unwind builds.

### Where barriers come from

`lower` carries proved specs, and MIR has erased what the test needs: references and raw pointers
are one kind of place, a move is a copy, and most unsafe operations (`Transmute`, `Offset`,
`CopyNonoverlapping`, a union read, a `static mut` store) are not calls. So barriers are not
decided from MIR. `rattle mir --panic unwind` writes facts from the compiler beside each MIR file,
in `OUTPUT.unwind`, and `mir-llvm emit --unwind` applies them. A line is `mode abort|unwind|library`
or `barrier ID REASON`, the id being the function's MIR id in hexadecimal; an abort crate lists
none, since all of its functions are barriers. Before U5 the file gets the `.rtm`'s checksum, so a
stale file is refused:

- **The facts, per function item, closures being items of their own:** whether typeck required
  `unsafe` anywhere in its body (`require_unsafe`, `compiler/typeck/src/checker/calls.rt`),
  whether its typed body may hold a linear value: one of its `Function::must_move` places has a
  type that the elaborator's `is_linear` finds neither trivial nor `Drop`, a bare type parameter
  with no `Drop` bound included (`Elaborated::is_free_of_linear`; a body the elaborator didn't
  record counts as holding one), and whether it writes or `&mut`-borrows a field of a type that
  has a `ghost` invariant, an `unsafe` method or a `Drop` with `unsafe` in it. Per crate: its
  mode.
- **A barrier function** is one of an abort crate, an `extern "C" fn`, a coroutine's `poll`, or
  one with any of those three facts. Every raise point in it is a barrier: each call gets a
  filter pad, and a raise of its own aborts.
- **Every other function passes a panic on** at every call.
- **Known functions take priority:** a call of `attempt`, `caught` or `unwinding` is never a
  barrier site, even in a barrier function.

This is coarse: a frame that holds a linear value anywhere, or touches an invariant anywhere, is a
barrier for all its calls. That is sound, and costs aborts that Rust would not have. U5 refines
the linear rule to call sites, with a set of the linear places that may be full at each call
written by `borrowck` (`compiler/borrowck/src/moves.rt`, which already tracks them), keyed by the
point of the body statement that produced each MIR `Call`, never by a count of body calls. Two lemmas back it, in `proofs/src/Barriers.antt`, over a model
of the typed body (statements, branches, loops and blocks) and of its lowering per statement as
`compiler/body/specs/Lowering.antt` writes it:

- **`call_indices_agree` is false as stated.** Lowering keeps the order, but not the count. A drop
  the elaborator wrote is a MIR `Call` with no call in the typed body, and a `transmute` is a
  call in the typed body with no MIR `Call` (`a_drop_is_a_mir_call_and_no_body_call`,
  `a_transmute_is_a_body_call_and_no_mir_call`). The same holds for `Replace`, `Await`, the
  `free_dyn` after a by-value `dyn` call on a `BoxDyn`, the other intrinsics, system calls,
  `abort` and opening a `dyn`. **Corrected, and proved (`call_keys_agree`):** key each MIR `Call`
  by the point of the body statement that produced it. `rattle mir` writes one entry per MIR
  `Call`, in the order of a walk of the MIR that enters each `Cond`, `Loop` and `Block` where it
  stands. Each statement contributes the calls its lowering emits: none, one, or two from the same
  point. The list of points equals the points of the MIR's `Call`s in that order, with branches
  and loops nested to any depth. `mir-llvm` then takes the n-th entry for the n-th `Call`, and
  never counts body calls.
- **`barrier_facts_agree` (proved):** the set written for each MIR `Call` is the may-be-full
  analysis of `moves.rt` at that call's statement: a `Branch` joins its arms, and a loop's head is
  its entry joined with one pass of its body (`sets_belong_to_mir_calls` lines the sets up with
  the MIR's calls). In any run, with any branch taken and any number of loop iterations, a linear
  place that is full at a call is in that call's set. So a call outside every set is a site where
  no linear value can be popped. The per-function facts (unsafe, `must_move`, writes to guarded
  fields) are read from typeck and the typed body as they stand, and stay as tested.

The facts fail closed: the file lists `passes ID` for each function a panic may leave, and
`mir-llvm` takes every function it finds no `passes` for as a barrier, so an abort crate, a body
whose elaboration failed and an id the two sides disagree on all abort. An `extern "C" fn`'s own
body is a barrier. typeck requires `unsafe` for two things only, a call of an `unsafe` function
type (direct, by method or through a pointer) and a raw pointer's `Deref`, and the facts look for
exactly those two in the typed body. Rattle has no unions; a type with a written `Drop` counts as
keeping an invariant.

### Rust crates that unwind as rustc's

The setting in `Cargo.toml` asks for what a Cargo build does, and its crates were written for
rustc, where any call may unwind. `mir-llvm emit --unwind-as-rust` reads the same facts with three
changes. `#![panic(unwind)]` and the library keep the rules above.

- **`unsafe` in a Rust crate is no reason for a barrier.** Neither is a write to a guarded field. A
  crate counts as one when its facts say `mode unwind`, which the library's never do. `extern "C"`
  stays a barrier, and so does a function with a local that holds a linear value of the library's.
- **Linear is decided per instance.** The facts are of a generic function, so `Vec<T, A>` is linear
  there for its allocator's bound. With the concrete types at hand, `mir-llvm` looks for each
  type's `Drop` impl, and clears a site when no local of the instance can hold a linear value.
- **A panic leaves a future's `poll`.** The frame's locals are dropped by the tails in `poll`. A
  panic out of the future it awaits first saves the locals as a suspension does, and then calls the
  frame's `drop`. Either way the state becomes the finished one, so a later drop of the future
  does nothing, and a later `poll` aborts.

**A library function that calls back while its `unsafe` code holds something open** may stop the
panic with `attempt`, put its state right, return, and let a caller with no `unsafe` go on with
`core::panicking::unwind::again`. `LocalKey::with` and `SetOnce::set_with` do so in an unwind build.

**A panic of `core`** first calls `core::panicking::unwind::tell`. In a program with `std` the back
end makes that a call of `std::rt::panic_from_core`, which runs the hook and unwinds with the message.

**A helper that returns.** A frame that writes no guarded field itself may call a helper that
does, and then a callee that panics. The frame passes the panic on.
- **Safe helpers are covered.** Rattle makes a `ghost` invariant a goal right after each field is
  written or lent mutably, not only at a return (`compiler/proving/statements/README.md`,
  "Invariants"). So a safe helper returns with every invariant it touched restored. A frame
  whose earlier calls left only such writes, and whose tail drops values or writes typed ones,
  meets the `#[unwinds]` goal of `Unwinds.antt` with no mark
  (`proofs/src/Helpers.antt`, `a_frame_after_safe_helpers_meets_the_goal`).
- **A helper with `unsafe` is not covered.** It can store into a guarded field through a raw
  pointer, which is not a field write and carries no goal, and return. Its safe caller then
  misses the goal, and a panic in its next call shows the catcher the broken invariant
  (`a_raw_store_in_a_helper_misses_the_goal`, `the_catcher_sees_what_the_helper_broke`).
- **The rule that closes it:** `compiler/proving` makes each guarded value that a function with
  `unsafe` can reach through an argument a goal at that function's return. A type with
  `impl Owns`, such as `Vec`, has no `ghost` invariant, and its contract already gives its value
  back owned at its type. Until that goal exists, the facts treat a call of a function whose body
  has `unsafe`, and that takes a `&mut` or raw pointer to a type with a `ghost` invariant, as a
  guarded write by its caller, so the caller is a barrier.

## 3. The runtime

All of this is linked only into an unwind program.

### The unwinder

**LLVM's libunwind, at the tag of the `clang-19` in use, compiled from source by `compile.sh` for
each target and linked statically.**

- The system unwinder, `libgcc_eh`, is ruled out. In a static binary it finds frames through
  glibc's `dl_iterate_phdr` and takes glibc's locks, and the runtime is freestanding
  (`runtime/runtime.c`, linked with `-static -nostdlib`: **read** in `compile.sh`).
- Writing an unwinder is ruled out. It would be about 1,500 lines of trusted C that interprets
  DWARF, and libunwind is the one LLVM's own output is tested against.
- x86-64 and AArch64 Linux both use DWARF call-frame information in `.eh_frame` and the same
  two-phase interface on the LLVM backend (`mir-llvm`), while Rattle's native x86-64 and ARM64
  backends emit compact sorted `RT_UNWIND_TABLES` in read-only memory (`proofs/src/NativeUnwind.antt`). The only per-target facts on LLVM are the two
  registers that carry the exception pointer and selector into a landing pad: RAX and RDX, X0 and
  X1.

A new file, `tools/mir-llvm/runtime/unwind.c`, supplies what libunwind needs from a C library:

- `dl_iterate_phdr`, which reports the one static image by reading the program headers from
  `__ehdr_start` and finding `PT_GNU_EH_FRAME`;
- `abort`, which is `rattle_user_abort`;
- the three `pthread_rwlock` calls libunwind makes, over the runtime's futex.

`compile.sh` adds `-Wl,--eh-frame-hdr` and compiles `runtime.c` with `-funwind-tables` for an
unwind program.

**Checked (U0):**

| Fact | Found |
|---|---|
| libunwind links freestanding | Yes, built by `runtime/unwinder.sh` with `-ffreestanding -fno-exceptions -fno-rtti -nostdinc++ -D_LIBUNWIND_IS_NATIVE_ONLY -DNDEBUG` and three more flags: `-D_LIBUNWIND_USE_DLADDR=0`, `-D_LIBUNWIND_NO_HEAP` and `-D_LIBUNWIND_REMEMBER_STACK_ALLOC`. It then needs `memcpy`, `memset`, `abort`, `dl_iterate_phdr` and the three `pthread_rwlock` calls, as expected, and also `dlsym`, `fprintf`, `fflush` and `stderr`, and on AArch64 `syscall` and `__errno_location`. `unwind.c` defines each. `dlsym` returns null, so libunwind falls back from glibc's `_dl_find_object` to `dl_iterate_phdr`. `fprintf` writes its format string unformatted, since libunwind prints only just before it aborts. `syscall` serves AArch64's check for a signal-return frame, and `errno` is a word in the thread's unwind area. |
| lld defines `__ehdr_start` and writes `PT_GNU_EH_FRAME` in a static link | Yes, with `-Wl,--eh-frame-hdr`. |
| libunwind allocates nothing on this path | Yes. The linked program has no `malloc` and nothing undefined. |
| It is safe on many threads | Yes. 16 threads each raise and catch 1,000,000 panics and the count is right, on both targets. `pthread_rwlock` is a reader-writer lock over the runtime's futex. |
| Frames with `"probe-stack"="inline-asm"` unwind | Yes, through a 160 KB frame on both targets. |

### The personality function

`rattle_personality` in `unwind.c` reads the language-specific data area that LLVM writes: the
header, the call-site table and the action table. It honors the pointer encodings the header
names. It never reads the type table, because the two clause kinds it needs differ by the sign of
the action's filter.

| At this frame's call site | Search phase | Cleanup phase |
|---|---|---|
| No landing pad | continue | continue |
| A pad with action 0 (`cleanup`) | continue | enter the pad |
| A catch action, filter above 0 (`attempt`) | handler found | enter the pad |
| A filter action, filter below 0 (a barrier) | abort now | abort now |
| No call-site entry covers the address | abort now | abort now |
| An exception of another class | abort now | abort now |

"Abort now" is `rattle_user_abort`: `ud2` or `udf #0`, status 132, as for any panic today. The
panic's message was already printed before `raise`.

**An unwinder failure is not an abort.** libunwind's own `abort`, an `_Unwind_RaiseException`
that returns anything but `_URC_END_OF_STACK` (a search that ran off the stack, which is a correct
abort), an exception of another class, a forced unwind, and a second caught panic before the first
was taken all print "unwinder failure: .." and exit with status 134. The differential tests then
never score a broken unwinder as a correct abort.

**Checked (U0),** each with a ten-line `.ll` file in `tests/unwind/facts/`, `llc-19` and `opt-19`
on both targets:

| Fact | Found |
|---|---|
| A function with a personality whose name LLVM does not know, `uwtable`, and no landing pad still gets a data area | Yes. Its call-site table covers the call with no landing pad, so the personality continues there. |
| `filter [0 x ptr] zeroinitializer` gives an action with a negative filter, and `catch ptr null` a positive one | Yes: -1 and +1. `cleanup` alone is action 0. |
| After `opt -O3` inlines a function with a barrier pad into a caller with a catch pad, the inlined call site's action chain lists the filter before the catch | Yes, and more: the inlined pad keeps only the filter, because LLVM drops every clause after an empty filter. The barrier's abort call must be declared `nounwind`; otherwise the inliner turns it into an `invoke` that unwinds to the outer catch. `mir-llvm` declares `@rattle_user_abort` `nounwind` in an unwind program. |
| `opt -O3` does not turn a barrier `invoke` into a `call` | Yes. |
| A `call` that may throw, in a function with pads, gets a call-site entry with no landing pad | Yes. |

The whole path runs too: a raise caught five frames up, a cleanup that resumes into a catch, and
a barrier under a catch, which exits with status 132 before the cleanup below it runs.

### The exception object

```
struct rattle_panic {
    struct _Unwind_Exception header;
    u64 payload_data, payload_table;
    u32 message_length;
    u8 message[192];
};
```

- **Class:** the eight bytes `DANGER\0\1`.
- **Where it lives:** a pool of 8 in the thread's unwind area, at byte 48 of the thread's
  block, after the five words that `runtime.c` keeps there. `_Unwind_Exception` is 16-byte
  aligned, so the area starts at 48 and not 40. In an unwind program `mir-llvm` reserves the
  block's first 4,096 bytes for the runtime and places the program's thread-locals after them. A
  program with no unwind crate keeps today's 40. The reserve is a link-time contract: `unwind.c`
  reads `rattle_unwind_area_bytes`, which only an unwind-mode emit defines, so an unwind runtime
  linked with an emit that did not reserve the area fails to link. Raising a panic allocates nothing, so it cannot fail for want
  of heap.
- **A ninth panic in flight on one thread is a resource abort,** status 133. It takes eight
  destructors, each catching a panic raised inside the one before. When a resource abort strikes
  is in the envelope (syntax-v3, principle 1).
- **The payload** is the two words of a `Box<dyn Any + Drop + Send>`. `core` has no heap, so a
  panic raised in `core` (a failed operator, a bad index, `Option::unwrap`) carries no box.
  `core::panicking::abort_at` copies its text into `message`, and `std` builds a `Box<String>`
  from it in `caught`. Text beyond 192 bytes is cut in the payload. The printed message is not
  cut.

### Raising, catching and resuming

- **`panic!` and the checks.** The library's panic paths end in `std::rt::end_in_panic` and
  `core::panicking::abort_at`, which call the `abort` intrinsic (**read**: `library/std/src/rt.rt`,
  `library/core/src/panicking.rt`). They call `unwind::raise()` instead. `core::process::abort`
  keeps the intrinsic: it always aborts.
- **`rattle_raise`** takes a pool entry, adds one to the global count of panics in flight and to
  the thread's own, and calls `_Unwind_RaiseException`. If that returns, it aborts with status
  132.
- **`rattle_caught`** subtracts one from both counts. `caught` moves the payload out and frees
  the entry.
- **`catch_unwind`** in `library/std/src/panic.rt` becomes: store the closure and a place for its
  result in a local, call `attempt` with a shim that runs one into the other, then return `Ok`
  with the result, or `Err(caught().into_box())`. Under the abort meaning `attempt` returns
  `false`, so the function is what it is today: it returns only if `f` does. Its contract in
  `panic.rt` stays true for proved, abort-mode builds.
- **`resume_unwind(payload)`** stores the payload and calls `raise` without the hook.
- **`panic_any(message)`** boxes the message, runs the hook, and raises.
- **The main thread** and every spawned thread run their closure under `attempt` in `std`, so
  the search always finds a frame, and `runtime.c`'s frames are never walked.

### Hooks

`library/std/src/panic/hook.rt` takes the hook out of its `Mutex`, calls it, and then calls
`mem::forget(hook)` with the note "A panic runs no destructor" (**read**). After a caught panic
the hook would be gone. It puts the hook back when the call returns, unless the hook itself
called `set_hook`.

**A panic raised inside a hook aborts,** with Rust's message, "panicked while processing panic".
`report` keeps a per-thread flag while the hook runs.

### Abort on a double panic

Rust has two rules, and both are kept:

1. A panic that **escapes** a destructor run by cleanup aborts. Here every call in a tail is a
   barrier (section 1), so the second panic's search stops at the tail's frame.
2. A panic raised and **caught inside** a destructor during cleanup is allowed. Two exceptions
   are then in flight, which is why the pool has more than one entry.

## 4. The library

### What may unwind at all

Rattle's library was proved safe with a panic as the end of the world. Its unsafe code may hold a
type's invariant open across a call: a `Vec` with its length set aside, a sort with a hole in the
slice. Under abort nothing sees that. Under unwinding the caller's cleanup drops the `Vec`.

Safe code cannot get into that state by typing alone, because a move from behind a reference is
refused (`Error::MoveOutOfBorrowed`, **read**: `compiler/elaborate/src/error.rt` and
`walk/places/uses.rt`). A type with a `ghost` invariant can: code in its crate may break the
invariant between two calls and restore it before the borrow ends.

**The rule,** decided by the compiler and never by a reader:

- **Safe functions unwind.** A function with no `unsafe` block and no write to a field of a type
  with a `ghost` invariant may be unwound through, in the library and in user crates alike. The
  compiler checks both conditions. This rests on `safe_code_stays_typed_after_a_tail`, below,
  which is proved before any code relies on it (U1).
- **Functions with `unsafe` are barriers.** So is any function that writes an invariant-carrying
  field. A panic whose search reaches one aborts at the panic point, before any destructor runs,
  exactly as every panic does today.
- **A barrier is lifted only by proof.** `#[unwinds]` on a function states, at each call that
  may unwind, a goal over its *footprint*: every place outside the frame that it can write,
  through a `&mut`, a raw pointer, interior mutability or a static. The goal has three parts:
  1. every place it lets the callee write satisfies its type's invariant at the call;
  2. its tail, run from the state at the call with those places taken as valid, drops only values
     that satisfy their invariants;
  3. after the tail, every place in its footprint satisfies its invariant.

  The mark is accepted only when `compiler/proving` generates that goal and the goal checks
  (U10). Until that goal exists, the mark is refused. There is no audited list, and a verdict
  never assumes one. `proofs/src/Unwinds.antt` proves the goal sound
  (`unwinds_goal_is_sound`). Unwinding from a raise to a catcher through frames that are each
  safe or `#[unwinds]`, with the goal holding for each, gives three results:
  - every tail drops only valid values;
  - every place in the footprint of the frame the catcher called is valid;
  - every place no popped frame can write is as it was when the catcher made its call.

  The places left over are locals of the popped frames, which nothing can reach. The goal first
  written here was "every value a tail will drop and every value behind a `&mut` the function
  holds is valid at the call". It is wrong in both directions, as checked counterexamples show:
  - It is too weak: a write through a raw pointer is outside it, and leaves the catcher a
    broken value (`the_written_goal_misses_a_raw_pointer_write`).
  - It is too strong: it refuses a guard whose `Drop` repairs the state in the tail, the way
    Rust's `sort_by` fills its hole (`the_written_goal_refuses_a_guard_that_repairs`,
    `a_guard_that_repairs_meets_the_goal`).

  The deliberately broken mark, a `set_len` before a call that may panic, fails the goal
  (`a_set_len_before_a_call_fails_the_goal`). Unwound anyway, it hands the catcher a broken
  `Vec` (`unwound_anyway_the_catcher_sees_a_broken_vec`).

The default is therefore the abort meaning Danger has today, so the worst case of a missing proof
is an abort Rust would not have had, never a double free.

**What this leaves aborting until its proofs exist:** a panic that unwinds through `Vec`'s
`push`, `extend`, `retain`, `drain` or `sort_by`, through `HashMap`, `VecDeque`, `Rc`, `Arc`, or
any other function whose body has `unsafe`. That covers a panic in a `sort_by` comparator, a
`retain` closure or a `HashMap` key's `hash`. A panic raised in user code and caught by user code
with only safe frames between, including `Option` and `Result` combinators, iterator adapters
over safe sources, `fmt` and `String` formatting, is caught as in Rust. U10 lifts barriers one
proved function at a time, in the order the crate corpus says they are reached.

**Recovery is a restart first.** Danger's recommended way to survive a panic is a supervised
restart of the `proc` that panicked, which the checker explores as a crash transition and which
needs no unwinding at all. `catch_unwind` exists so that Rust code which relies on it compiles
and behaves as in Rust wherever its frames are safe.

**To prove,** `safe_code_stays_typed_after_a_tail` in `Landing.antt`: for a function with no
`unsafe` and no write to an invariant-carrying field, after any tail runs, every place still
reachable holds a value of its type. The cases not yet ruled out are an emptied `Box`
(`Use::Emptied` in `drops.rt`), a pinned value, and a coroutine frame that unwinds in `poll`.
Until the proof covers each, a site inside a coroutine's `poll` and a site with an emptied box
in scope are barriers. Only a Rust crate's futures pass a panic on, as below, and with no proof.

### `Mutex` poisoning

The Rust dialect already has Rust's signatures: `lock()` returns `LockResult<MutexGuard<'_, T>>`,
always `Ok`, and `is_poisoned()` returns `false` (**read**:
`library/third_party/rust/std/src/lang/rust/sync/mutex.rt`). So `.lock().unwrap()` compiles
today. What changes is that the result can be `Err`.

- **The flag.** The dialect's `Mutex<T>` wraps Rattle's `sync::Mutex<T>` and gains a
  `poisoned: AtomicBool`. Rattle's own `Mutex`, which proofs and leveled locks use, does not
  change, and its `lock()` still returns the guard.
- **The guard** records `unwinding()` when it is made. Its `drop` sets the flag if `unwinding()`
  is now true and was false then. This is Rust's rule: a guard taken and released by a
  destructor during cleanup does not poison.
- **`lock()`** returns `Err(PoisonError::new(guard))` if the flag is set. `into_inner`,
  `get_mut` and `try_lock` follow. `clear_poison` clears it.
- **`RwLock`** in the same directory poisons on a write guard only, as Rust's does. `Once` and
  `LazyLock` poison as Rust's do, in the dialect only.
- **`unwinding()`** in the unwind flavor is one load of the global count of panics in flight and,
  only if that is not zero, a read of the thread's count. In the abort flavor it is `false`, and
  the guard's code is today's.

**The flag exists only in a program that has an unwind crate.** Within one program the layout
is shared by both flavors, since an abort crate and an unwind crate may share a `Mutex`. The
poison flag is selected via `cfg(panic = "unwind")` across both the LLVM backend and Rattle's
native x86-64/ARM64 backends, so the layout is chosen per build for the whole program. A program
with no unwind crate keeps today's `Mutex<T>`, byte for byte and instruction for instruction. In an unwind program the flag fits in the padding after the futex
word when `T` is aligned to 8 bytes, and otherwise `Mutex<T>` grows by up to 4 bytes there,
which `rustc`'s `Mutex<T>` pays too.

### `UnwindSafe` and `RefUnwindSafe`

They stay as they are: implemented for every type (**read**: `library/std/src/panic.rt`).
`AssertUnwindSafe` stays. Rust code compiles unchanged, and code Rust would refuse for a missing
`UnwindSafe` compiles here.

The cost is the lint. In Rust these traits are a lint about logic and not a safety rule: safe
Rust is memory-safe after a caught panic without them. Here memory safety after a caught panic
rests on tails and barriers. The comment on the traits ("nothing sees a value after a panic")
becomes false and is corrected.

### Threads

- **Dialect `thread::spawn`.** The thread's root runs the closure under `attempt`. On a panic it
  stores the payload in the shared result. `JoinHandle::join` already returns `Result<T>`
  (**read**: `library/std/src/lang/rust/thread.rt`) and now returns `Err(payload)`.
- **A panicked thread that nobody joins** ends, and the process goes on, as in Rust.
- **Rattle's own `thread::spawn`,** whose `join(self) -> T` has no `Result`: `join` raises the
  thread's payload in the joining thread with `resume_unwind`. In an abort-flavor caller that
  aborts, which is today's outcome.
- **`thread::scope`** raises after joining all its threads if any panicked, as Rust's does.
- **`thread::panicking()`** is `unwinding()`.
- **Thread-local destructors** run after the root's `attempt` returns, as they do after a normal
  return.

## 5. Mixing crates

**An abort crate calling an unwind crate.** The abort crate's frames are barriers. A panic in the
unwind crate that no `attempt` below the abort frame catches aborts at the panic point, with no
destructor run. Seen from the abort crate, a callee's panic aborts, which is its meaning today.

**`catch_unwind` written in an abort crate** returns only if its closure does, as its
documentation says today. The closure is the abort crate's code, so its frame is a barrier.

**An unwind crate calling an abort crate.** A panic raised under the abort crate's code meets the
abort crate's frame, a barrier, and the search aborts before any destructor runs.

**Library code is the build's.** In an unwind build the library is compiled once, with
`cfg(panic = "unwind")`, and called alike from every crate. An abort crate's own functions keep
their instructions, but each of their calls is a barrier `invoke`, and library code inlined into
them brings its own pads. A table or function pointer made anywhere refers to that one library
code.

**`extern "C"`.** A panic that reaches an `extern "C" fn` defined in Danger aborts, in both
directions, as in Rust since 1.81. The LLVM path cannot call through the C ABI at all yet
([llvm-backend.md](llvm-backend.md), "Not covered").

**`extern "C-unwind"`** is refused at compile time until that C ABI path exists. Then:

- A Danger panic may pass through C frames compiled with unwind tables. C frames have no
  personality, so nothing runs in them.
- A foreign exception that reaches a Danger frame aborts. The personality checks the class.
- C++ frames need their own personality from `libstdc++` or `libc++abi`, which a freestanding
  static link does not have. Linking one is a separate decision.

The parser accepts any ABI string, and resolve refuses every one but `"C"` on a function, with
"not supported yet: an `extern fn` whose ABI isn't "C"" (`compiler/resolve/src/headers/extern_function.rt`,
`check_abi`). So `"C-unwind"` is refused today, and stays refused with no change (**checked**:
`fork/c_unwind_refused.rt`).

## 6. The model and the checker

### What a panic means in `danger check`

For an abort crate, nothing changes: a panic is a terminal failure state (S8).

For an unwind crate, the explorer runs the reference meaning of section 1. The interpreter it is
built from ([rattle-fork.md](rattle-fork.md), F3) already has it.

- **A panic is local control flow.** `raise`, the search, a tail's drops of local values,
  `resume`, `attempt` and `caught` read and write only the thread's own frames and its panic in
  flight. They are not interleaving points, and they add no transition kind.
- **A panic the search finds no catch for is a violation,** reported at the panic point with the
  reason: a barrier (with its site and the linear value or the unmarked function), an abort
  crate's frame, or a proc's root. This is today's verdict, and the state is today's terminal
  state.
- **A caught panic is ordinary behavior.** Exploration goes on from the catching frame.
- **A proc that panics to its root** is a violation by default. A proc set marked
  `#[may_panic]` instead ends in a `panicked` state that predicates can read as
  `panicked(worker[i])`, beside `done`.
- **`#[total]` still means no panic at all,** caught or not.
- **Anchoring** (principle 7) is unchanged: `aux` code in a tail belongs to the most recent
  interleaving operation its thread executed.

### Cleanup and Lipton reduction

A step is `(R | N) L*`: one interleaving operation, then local code and left movers. A panic
happens in the local code. What a tail then does is one of these:

| A tail's action | Class | Effect on the step |
|---|---|---|
| Drops a local value, frees memory | local | stays in the step |
| Unlocks (a guard's drop) | left mover, by `Locks.antt` | stays in the step |
| Sends (a destructor that sends) | left mover, by `Mailboxes.antt` | stays in the step |
| Sets a poison flag | an atomic store | see below |
| Locks, receives, or loads or stores an atomic (a destructor that does) | an interleaving point | the step ends before it, and the thread's next step starts there, still unwinding |

So a thread can be between steps partway through a tail. Its panic in flight and its position in
the tail are part of the state and are hashed.

**The poison store.** By principle 6 a store to an atomic is an interleaving point, which would
split every poisoning into two steps. It need not: the guard's `drop` sets the flag while the
thread holds the lock, and `lock()` reads it after acquiring. Only `is_poisoned()` reads it
without the lock. The explorer keeps the store in the step, and treats `is_poisoned()` as an
interleaving point.

**To prove:**

| File | Declaration | Claim |
|---|---|---|
| `proofs/src/Unwind.antt` | `local_events_move_left` | On a state that is a product of per-process parts and a shared part, an event that reads and writes only its own process's part satisfies `LeftMover` from `Reduction.antt`. So `raise`, tails' local drops, `resume` and `attempt` may be marked `moves_left`, and `reduction` applies to traces that contain them. |
| `proofs/src/Unwind.antt` | `a_tail_can_always_finish` | A tail's left movers (unlocks of locks the thread holds, sends) are enabled in every state. This is the step-completion fact that `proofs/README.md` lists as missing for ordinary steps; the proof covers both. |
| `proofs/src/Poison.antt` | `a_store_under_the_lock_moves_left` | A store to a location that other processes read only while holding lock `l`, made by a process holding `l`, satisfies `LeftMover`. |
| `proofs/src/Poison.antt` | `an_unlocked_read_does_not` | A two-process trace where `is_poisoned()` without the lock tells the two orders apart. This is why that read stays an interleaving point. |
| `proofs/src/Landing.antt` | the five of sections 1, 2 and 4 | The tables agree with the reference meaning; runs agree before the first raise; a tail drops each full part once; no linear value is popped; safe code stays typed. |

`Unwind.antt` and `Poison.antt` share the gap that `Mailboxes.antt` and `Locks.antt` already
have: each is about one component of the state, not Danger's whole state.

For the MIR explorer, run `danger test` once with `--explorer mir` and once with
`--explorer mir --fine`. The latter gives sends and unlocks their own transitions.

### Danger's own `lock`

A panic inside a Danger `lock` block drops the guard during cleanup. The
Rust dialect mutex records poison. The [Danger lock helper](../rattle/rattle/library/std/src/danger.rt)
takes the guard from either result of `lock` or `Condvar::wait`, leaving the
poison flag visible to Rust callers. The next process can inspect data exactly
as the panicking process left it. In `unwind_worker.dg` the auditor acquires
the lock before reading the pair. It records a mismatch in auxiliary state
so the invariant never reads protected fields without a guard.

A leveled lock is not affected. S6 forbids calling a function that is not total while one is
held, so no panic can occur under it.

### The prototype

`danger-rt` runs a model's step as a Rust closure under `catch_unwind` and reports a panic as a
failure (**read**: `crates/danger-rt/src/check.rs`, `StepPanic`). It cannot hold a thread
partway through a tail. For a file with `#![panic(unwind)]`, local `danger check` gives
no verdict and `danger test` marks the expectations deferred. Both print
the command for rerunning the same input with the MIR explorer.

## 7. Release speed

**A program with no unwind crate is not changed at all.** No instance is in the unwind flavor, so
nothing may unwind, no `invoke`, personality or `uwtable` is emitted, and `unwind.c` and
libunwind are not linked. The test is that `mir-llvm emit` writes byte-identical `.ll` for every
program in `tests/programs/` and `bench/` before and after each milestone. A program with no unwind
crate keeps today's `Mutex<T>`, byte for byte and instruction for instruction.

**An abort crate in an unwind program** keeps its instructions. Its calls into unwind code become
barrier `invoke`s. The test compares the disassembly of each abort-crate function against the
same function in a program with no unwind crate.

**An unwind crate pays on the non-panic path:**

| Cost | Instructions on the non-panic path | Same in `rustc -O` |
|---|---|---|
| `invoke` in place of `call` | none; a call-site table entry | yes |
| Tails and pads | none; cold code after the function's hot blocks | yes |
| `catch_unwind` | none on entry; one indirect call that LLVM inlines | yes |
| A drop flag that only a tail reads | a one-byte store where the value is moved, when the value is `Either` at a checked call | yes, rustc's drop elaboration adds the same flag |
| Lost optimizations: no tail call at a checked site, values kept alive for a tail | varies | yes |
| Poison check in the dialect's `Mutex` | one global load and branch in `lock` and in the guard's drop, and one load of the flag | yes |
| `.eh_frame`, `.gcc_except_table` | none; binary size | yes |

No check is added to a call or a return. Unwinding is driven by tables, as in rustc.

**The gate** ([CONTRIBUTING.md](../CONTRIBUTING.md#rules-for-every-change): release speed is never traded away): each program in
`bench/`, with `#![panic(unwind)]` added and built by the LLVM backend, runs within measurement
noise of the same program built by `rustc -O`, whose default is also to unwind. A bench that
fails the gate blocks the milestone that caused it.

## 8. Verdicts

- **Unwind verdicts** (`rattle verdict --panic unwind`) check contracts on the abort elaboration, enforce strict barriers (refusing `--unwind-as-rust`), and rely on `proofs/src/NativeUnwind.antt` for the native unwinder, array binary search, frame/pool invariants, policy-coupled safety, and barrier soundness.

```
mutual_exclusion: holds                         checked, workers = 3
  meaning:    unwind (reference: MIR interpreter, compiler/interpreter)
  panics:     none reachable within these bounds
              so this run set equals the abort meaning's (Landing.antt,
              runs_agree_before_the_first_raise)
  backend:   LLVM. Trusted: mir-llvm, LLVM 19, lld, runtime.c, unwind.c, libunwind
```

When a panic is reachable, the `panics` line changes:

```
  panics:     2 caught (src/server.dg:88, src/server.dg:131), explored
              1 aborts at a barrier: linear value `ticket` live at src/server.dg:140
```

The rules:

- **The meaning is named on every verdict of an unwind crate,** with its reference.
- **Checked verdicts** are about the unwind meaning. With no panic reachable within the bounds,
  the verdict also states that it holds for the abort meaning, citing the proof.
- **Proved facts** (contracts, `#[total]`, levels, type invariants) are proved on the abort
  elaboration. Each is printed with its reach:
  - `#[total]` and `#[never_panics]` functions cannot raise, so their facts hold under both
    meanings.
  - Any other proved fact holds on every run up to the first caught panic. After one, an
    `ensures` of a function that returned still holds, but a type invariant of a value that an
    unwound function was changing may not. The verdict prints "proved for runs without a caught
    panic" for these, unless every function that writes the type is `#[unwinds]`.
- **A barrier abort is a violation,** listed with its site and cause.
- **"Proved, LLVM"** keeps its meaning from syntax-v3: the theorem reaches MIR, and the
  translation is trusted. For an unwind crate the trusted list also names `unwind.c`, libunwind,
  the personality function, and the reading of checks in `mir-llvm`.
- **The prototype** prints "unwind crate: caught panics are not explored" in place of the
  `panics` line.

## Implementation plan

Each milestone ends with a test that shows it done. `x86` means natively on x86-64 and `arm`
means under `qemu-aarch64`.

**U0. The outside facts.** `tools/mir-llvm/tests/unwind/facts.sh` runs every fact marked
**checked** on this page: the fork facts with test crates (`--rattle-build`), the rest with
`llc-19`, `opt-19`, `ld.lld`, `llvm-readelf` and a harness of hand-written `.ll` landing pads over
`runtime.c`, `unwind.c` and libunwind.
*Done when:* the script passes on both targets. A fact that fails changes the design where it
matters before U1 starts.

**U1. The proofs the form rests on.** `proofs/src/Landing.antt` with
`tables_agree_with_checked_returns`, `runs_agree_before_the_first_raise`,
`a_tail_drops_each_full_part_once`, `a_linear_value_is_never_popped` and
`safe_code_stays_typed_after_a_tail`, or the barriers that stand in for its open cases.
*Done when:* `proofs/check.sh` passes and `proofs/README.md` has their rows.
- Proved, `tables_agree_with_checked_returns`, for the search order of "The reference meaning",
  which tests a frame's flavor before `attempt`. The opposite order is refuted
  (`the_written_search_catches_in_an_abort_crate`, `the_tables_abort_there`).
- Proved, `runs_agree_before_the_first_raise`: the unwind run is the abort run up to the first
  `raise`, then the tail that follows it.
- Proved, `a_tail_drops_each_full_part_once`: given that each `Either` part's flag equals its
  fullness at the call.
- Proved, `a_linear_value_is_never_popped`: given the barrier rule of section 2 at every frame.
- Proved, `safe_code_stays_typed_after_a_tail`: given that safe code moves out of no outer place
  and writes no invariant field (a `&mut` lend of one counts as a write). The assignment's tail is
  needed (`without_the_assignment_tail_a_place_is_left_dropped`). An emptied `Box`, pinned values
  and `poll` stay barriers.

**U2. The runtime.** `runtime/unwind.c`, the vendored libunwind, and `compile.sh --unwind`.
Hand-written `.ll` fixtures in `tests/unwind/`: raise and catch, cleanup then resume, a barrier,
a panic inside a tail, a nested caught panic, the 16-thread loop, the 160 KB frame.
*Done when:* every fixture prints its expected lines and exit status on x86 and arm, and a link
with no `malloc` succeeds.

**U3. The setting, the known functions, barriers and catching.** `--panic`, `cfg(panic = ..)` in
`.rt` files, `#![panic(unwind)]` in `compiler/resolve`, the refusals, the Bazel switch, and the
`OUTPUT.unwind` sidecar file. Under `cfg(panic = "unwind")`: `library/core/src/panicking/unwind.rt`, panic paths
that call `raise`, `catch_unwind`, `resume_unwind` and `panic_any`, and a hook that is put back.
The compiler's facts of "Where barriers come from" come here and not in U6, because no frame may
pass a panic on before they exist. Under `--panic unwind`, `catch_unwind` asks `F: Drop` and
`R: Drop`, so that the frame that calls `f` must move nothing. `mir-llvm` gains the item-id
matches, the barrier functions, `invoke` for `attempt`, and an unwind mode with no `nounwind`
definitions, personalities, `uwtable` and the thread area. Until U4, a frame that
passes a panic on leaks what it holds, which is safe because what can't be leaked is linear and
a barrier.
*Done when:*
- `tests/programs/unwind_catch.rs` (a panic caught across frames that hold nothing to drop)
  prints the same lines as the same file built by `rustc`;
- every existing program's `.ll` is byte-identical to before;
- `differential.sh` still reports 0 disagreements;
- the library's MIR under Rattle's backends passes the upstream tests;
- On `mir-llvm` (LLVM backend), `rattle build` on a crate with `#![panic(unwind)]` requires `--panic unwind` (Rattle's native backends support `--panic unwind` directly).

**U4. Tails.** A new `compiler/elaborate/src/drops/unwind.rt` adds an unwind exit to `Tails` at each call and plans
its releases with `Flow`. `compiler/lower` writes the check. The interpreter gains the reference
meaning. `mir-llvm` emits `invoke`, pads and `resume`, and gains `erase`.
*Done when:*
- `tests/programs/unwind_drops.rs` prints one line per destructor and covers reverse order, a
  value moved in one branch (a flag), a partly moved struct, an assignment whose old value's
  drop panics, a `Box` with its value moved out, and a panic in a loop. The interpreter, LLVM on
  x86, LLVM on arm and `rustc` all print the same lines;
- the erasure test passes for every function of the seven library crates.

**U5. Linear values and generic code.** The barrier form at sites with a live linear value. The
drop facts in the `OUTPUT.unwind` file, and `borrowck`'s per-call sets of full linear places.
*Done when:*
- `tests/programs/unwind_linear.rt` (a panic under a frame holding a linear value, inside
  `catch_unwind`, with a destructor that prints in a frame below) exits 132 and prints nothing
  from the destructor, under the interpreter and LLVM on both targets;
- `unwind_generic.rs` shows a caught panic under `HashMap::insert` with a `String` key going on,
  and the same with a linear key type exiting 132.

**U6. The library.** The compiler's test for safe functions and the barrier at every function
with `unsafe` or an invariant-carrying write. Poisoning for the dialect's `Mutex`, `RwLock`,
`Once` and `LazyLock`, present only in unwind programs. Thread roots, `join`, `scope`,
`thread::panicking`.
*Done when:* `tests/programs/unwind_std/` prints what `rustc` prints for a poisoned `Mutex` and
`into_inner` on the error, a guard taken in a destructor during cleanup, `join` returning `Err`
with a downcast payload, `panic_any` with a custom type, a custom hook that survives two panics,
and a panic caught through `Option::map` and an iterator adapter over a range. A panic in a
`sort_by` comparator and in a `retain` closure exits 132 with the barrier named. A no-unwind
program's `Mutex<T>` has the same size and code as before.

**U7. Mixing.** Fixtures with one abort crate and one unwind crate, calling each way, through a
closure and through a `Box<dyn Fn>`.
*Done when:* each exits as section 5 says, and the disassembly of every abort-crate function
matches its disassembly in a program with no unwind crate, except at barrier call sites, for
each function into which no library code was inlined.

**U8. The speed gate.** `bench/` with the setting.
*Done when:* the table of section 7's gate is in [llvm-backend.md](llvm-backend.md), each row
within noise of `rustc -O`, and the no-unwind `.ll` identity test is in CI.

**U9. The checker.** `proofs/src/Unwind.antt` and `proofs/src/Poison.antt`. The explorer hashes
the panic in flight, keeps tails' movers in the step, and reports barrier aborts. `#[may_panic]`
and `panicked(..)`. The verdict lines of section 8. The prototype's notice.
*Done when:*
- `proofs/check.sh` passes;
- `examples/unwind_worker.dg` (a worker that panics under a `lock` block, is caught by its
  supervisor loop, and leaves the protected data half updated in the `torn` variant) has
  `expect` lines that pass in both atomicity modes: the invariant holds in the base variant and
  fails in `torn`, with a trace through the tail's unlock;
- `examples/unwind_linear.dg` expects a barrier abort and gets it;
- `scripts/verify.sh` passes.

**U10. Closing the gaps.** A hidden `Drop` witness for each type parameter in unwind builds, so
generic code drops and does not leak. A proof goal in `compiler/proving` for `#[unwinds]`, the
footprint goal of section 4 that `Unwinds.antt` proves sound, and
the marks it admits on the library, starting with `Vec`'s `push`, `extend` and `retain` and
`sort_by`. `extern "C-unwind"`, after the C ABI path.
*Done when:* `unwind_generic.rs` shows the `String` key's destructor running and `rustc` agrees,
the goal refuses a deliberately broken `#[unwinds]` (a `set_len` before a call that may panic),
and the `sort_by` and `retain` programs of U6 now print what `rustc` prints.

**When U9 is done,** S8 and the unwinding row of the ledger in [syntax-v3.md](syntax-v3.md),
"Panics and aborts" in [llvm-backend.md](llvm-backend.md), the unwinding row in
[rattle-fork.md](rattle-fork.md) and "Against Rust" in [power.md](power.md) state the new
standing.

## Where U4 to U10 stand

The implementation lives under `rattle/rattle`. The [unwinding](../proofs/src/Unwind.antt)
and [poisoning](../proofs/src/Poison.antt) models are checked by `proofs/check.sh`.
Those proofs address individual transitions. The tests below exercise the
implementation on bounded inputs.

**Where the code departs from the plan above:**

- **The check is written in the elaborator's draft** (`compiler/elaborate/src/drops/unwind.rt`),
  not in `compiler/lower`, so the typed body has the check and lowering is unchanged. When the
  result needs a drop, the call writes into a temporary that is moved into the destination after
  the `Cond`. The tail ends `Call(_, resume, []); Unreachable`.
- **Some calls have no check yet:** calls under an opening, calls inside a scope with a `finally`,
  calls in derived bodies, and the elaborator's own drop calls. Each passes
  the panic on and leaks what its frame holds. That is safe, because a linear value is still a
  barrier. The `Replace` tail is not written yet, so an assignment whose old value's drop panics
  is wrong until it is.
- **The per-call linear sets come from the driver,** in `compiler/driver/src/unwind_facts/sites.rt`,
  which runs its own may-be-full pass over the typed body, after `Barriers.antt`. `borrowck`'s
  `moves.rt` is unchanged. If it cannot key a body's MIR calls to the statements that wrote them,
  the whole function stays a barrier.
- **Facts gained four line kinds** in `OUTPUT.unwind`:
  - `calls ID N`: the function has N MIR calls, in the walk order of "Where barriers come from".
  - `site ID K`: call K is a barrier.
  - `site ID K params I,J`: call K is a barrier where type parameter I or J is linear.
  - `drop TYPEID always|never|params I,J`: whether a type's values can be dropped.

  `mir-llvm` and the interpreter treat a function as a barrier when their own call count differs
  from N, or when a type has no `drop` line. So the facts still fail closed.
- **`mir-llvm erase UNWIND_MIR ABORT_MIR`** compares the two files (`tests/unwind/erase.sh`). It
  takes any unread variable that is only ever set to a constant as a flag. The library's
  whole-function panic twins are expected to differ.
- **`#[unwinds]` is checked in the driver** (`compiler/driver/src/unwinds_goal.rt`), not by a
  goal in `compiler/proving`. A mark is accepted only when no call that may unwind follows a
  possible break of a guarded value, on any path. That covers `Helpers.antt`'s case and refuses
  every repair guard. A mark clears a function's `unsafe` reasons. It never clears a linear site,
  a coroutine or `extern "C"`.
- **The MIR explorer runs the two bundled unwind examples.** The compiler
  emits facts for the program and a separate unwind standard library. A
  call may be followed by a store of its return local before the `unwound`
  test. The [interpreter](../rattle/rattle/compiler/interpreter/src/denotation/frame.rt)
  skips only that matching store when handling a panic, because no result
  was initialized. An unrelated store cannot count as part of the call.
  In both atomicity modes `unwind_linear.dg` aborts at a barrier when a linear
  ticket is live and passes without it. The ticket is declared in a Rattle
  module so it has no implicit Rust drop. In `unwind_worker.dg` the normal
  worker passes and `torn` violates `balanced`.

**Closed since, as written:**

- **U4.** An assignment over a place that is never empty swaps the new value in with
  `core::mem::replace`, then drops the old value. A panic in that drop then leaves the new value
  for the caller's cleanup.
- **U6.** `mir-llvm`'s `@rattle.root` and the interpreter catch a panic at `main`'s root, which
  exits with status 101. Rattle's threads catch their panics, and `join` raises the payload again.
  The dialect `Condvar` gives `Err` on a poisoned mutex.
- **U7 and U8.** `unwind_differential.sh` runs the mixing and erase tests.
  `differential.sh --identity-before` runs the `.ll` identity test, and `scripts/bench-quiet.sh`
  adds an unwind release build.
- **U9.** `#[may_panic]` procs and `panicked(P)` reach the fork's model build. The prototype reads
  `panicked(P)` as always false.
- **U10.**
  - The hidden `Drop` witness is `core::panicking::unwind::InTail<T>`. `mir-llvm` turns it into the
    concrete type's drop, an abort for a linear type, or a leak where it cannot build the witness.
  - The interpreter gives `InTail` the same meaning, from the same facts.
  - `retain` has an `#[unwinds]` twin that never leaves a broken state between calls. `sort_by`
    keeps the abort library's code and stays a barrier, so a panic in its comparator aborts with
    status 132. An index sort that needed no guard was slower than `rustc`'s, and a repair guard
    needs the footprint goal, because every sort frame runs under `with_slots`.

**Still missing:**

| Milestone | Missing |
|---|---|
| U4 | Checks after the elaborator's own drops: a panic there leaks the frame's other values |
| U6 | `LazyLock` and `OnceLock` stay barriers. `Mutex<dyn Trait>` has no unwind form. Detached Rattle threads still abort. |
| U9 | The explorer matches a tail's left movers by name |
| U10 | `sort_by` unwinding, which waits on the footprint goal. The interpreter's linear check stops at 4,096 types, and `mir-llvm`'s has no limit. Tuples, and impls with a bound other than `Drop`, leak. The full footprint goal in `compiler/proving`, and the helper-return goal (the `guarded-pointer` rule stands in for it) |

## Native Rattle backends

Rattle's native x86-64 (`--baseline`, dev, `-O3`, and `--incremental`) and
ARM64 (`aarch64-linux` ELF64 and `arm64-macos` Mach-O, including
`Arm64Incremental` and `arm64-link`) backends emit self-contained two-phase
unwinders with zero external libunwind or C runtime dependency:

- **Compact sorted tables.** x86-64 embeds header-indexed binary tables (no magic prefix; offset 0 is `sites_off: u32`) covering all four
  frame layouts (`x64_baseline`, `x64_quick`, `x64_optimizing`,
  `x64_optimizing_lowered`). ARM64 embeds `RT_UNWIND_TABLES` in read-only
  memory with strictly ascending 4-byte-aligned `call_ret_off` entries and
  frame-pointer unwinding restoring `X19..X25` and `D8..D15`. Unlisted sites
  fail closed as barriers.
- **Per-thread panic pool.** An 8-slot TLS panic pool holds active panics per
  thread; overflow fails closed as a resource abort, and escaping panics from
  cleanup tails abort at barrier sites.
- **Tail-call barriers.** Calls that must preserve a barrier frame disable tail
  calls so the barrier frame remains on the stack during phase-1 search.
- **Formal proofs (`proofs/src/NativeUnwind.antt`).** Proves sorted lookup
  agreement and unlisted-as-barrier fail-closed behavior, per-backend frame-step
  soundness on x86-64 and ARM64, 8-slot TLS panic pool round-trip/nesting/overflow
  and double-panic barrier abort, tail-call barrier soundness (with counterexample
  for erasing a barrier), and strict-barrier verdict soundness (with counterexample
  for `--unwind-as-rust`).
- **Post-link validation.** `danger validate-arm64` checks sectionless static
  ELF64 and Mach-O64 binaries, verifying the exact `emit_phase2` callee-saved
  restore sequence, the `emit_lookup` loader, and that `RT_UNWIND_TABLES` resides
  in a non-writable segment with sorted, aligned, bounded, valid entries.

## Open questions, by risk

1. **How much of the library a proof can clear.** Every proof of the library took a panic as the
   end, so each function with `unsafe` stays a barrier until its `#[unwinds]` goal checks. That
   is safe by construction, and its cost is usefulness: until U10 clears `Vec`, `HashMap` and
   sort, a panic through them aborts where Rust would let `catch_unwind` take it. If the goal
   proves hard for some function, that function stays a barrier.
2. **`safe_code_stays_typed_after_a_tail`.** If it fails for a construct, safe code in an unwind
   crate needs a barrier there, and the three known suspects already have one.
3. **Barriers through inlining.** The design rests on LLVM keeping a filter clause first after
   inlining. U0 checks it for one shape. A pass could still reorder or drop it in a shape the
   check misses. The fallback is a distinct catch type and a personality that reads the type
   table.
4. **The leak in generic code** until U10. It is safe, and a server that catches a panic per
   request leaks per panic.
5. **The coarse barrier rule** of U3 aborts any panic under a frame that holds a linear value or
   touches an invariant anywhere. U5's per-call sets narrow the first; the second waits on
   `#[unwinds]` (U10).
6. **A proc's panic.** `#[may_panic]` and `panicked(..)` are new words in the grammar. They need
   the parser work that every contextual word needs ([rattle-fork.md](rattle-fork.md), F1).
