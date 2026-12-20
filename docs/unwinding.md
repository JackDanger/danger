# Unwinding

Danger supports Rust's unwinding on the LLVM back end only, for crates that ask for it (per Jack,
2026-12-20). A crate without the setting keeps today's meaning: a panic aborts, and no destructor
runs ([syntax-v3.md](syntax-v3.md), S8).

This page says how. Paths are in the fork (`github.com/JackDanger/danger-rattle`, branch `danger`)
under `rattle/` unless they start with `docs/`, `proofs/`, `examples/`, `crates/` or `bench/`,
which are in this repo.

Each claim below is marked by how it is known:

- **read**: read in the code at the path given.
- **checked**: a fact about LLVM, lld, libunwind or the fork that
  `tools/mir-llvm/tests/unwind/facts.sh` runs, on x86-64 natively and on AArch64 under
  `qemu-aarch64` (milestone U0).
- **to prove**: a soundness claim with a named proof to add to `proofs/`.

## The decisions

| # | Question | Decision |
|---|---|---|
| 1 | Where cleanup paths come from | The front end writes them as ordinary MIR: a check after each call that may unwind, guarding a tail of drops. No new statement. A few library functions with known ids give the checks their meaning. `mir-llvm` turns each check into an `invoke` and a landing pad. |
| 2 | Linear values | A call site with a live linear value is a barrier. A panic whose search reaches a barrier aborts at the panic point, before any destructor runs. |
| 3 | Runtime | LLVM's libunwind, linked statically, with Danger's own personality function in C. Two-phase. Exception objects come from a per-thread pool. |
| 4 | Library | Safe library code, with no `unsafe` and no write to an invariant-carrying field, may be unwound through, decided by the compiler. Library code with `unsafe` is a barrier until a proof goal for it checks. No function is ever cleared by audit. The Rust dialect's `Mutex` poisons as Rust's does, and `join` returns `Err`. |
| 5 | Mixing | An abort crate's frames are barriers. Library functions are compiled once per caller mode, so an abort crate's code does not change. `extern "C"` is a barrier both ways. `"C-unwind"` is refused until the C ABI path exists. |
| 6 | Model | A panic is local control flow, not a transition. A caught panic is ordinary behavior. A panic that reaches a barrier or a thread's root is a violation, as now. |
| 7 | Speed | A program with no unwind crate gets byte-identical LLVM IR. An unwind crate pays what `rustc -O` pays: tables, cold code, and the poison check. |
| 8 | Verdicts | An unwind verdict names the second meaning, its reference (the MIR interpreter), and whether a caught panic was reachable. With none reachable, it is a verdict about the abort meaning too. |

## The setting

A crate root says `#![panic(unwind)]`. There are three modes:

| Mode | Written | Who has it | Meaning |
|---|---|---|---|
| abort | nothing | every crate today | A panic aborts. Unwinding never passes through this crate's frames. |
| unwind | `#![panic(unwind)]` | a user crate that asks | A panic unwinds, and this crate's frames run their cleanup. |
| inherit | `#![panic(inherit)]` | `core`, `os`, `access`, `heap`, `global`, `alloc`, `std` | Each function is compiled for its caller's mode. |

The setting is a crate attribute and not a build-rule attribute, because a `.dg` file is the whole
experiment ([syntax-v3.md](syntax-v3.md), principle 9) and the prototype has no build rules. A
`rattle_library` rule reads it from the root, as it reads `#![targets(..)]`.

- **Where it is read.** `compiler/resolve/src/collect.rt` already handles root inner attributes
  (**read**: the `ItemKind::InnerAttribute` arm for `module.id() == self.names.root()`). The mode
  joins `targets` in the crate's interface (`compiler/resolve/src/interface.rt`).
- **Rattle's back ends refuse an unwind crate.** `compiler/driver` reports "crate NAME is
  `#![panic(unwind)]`, which only the LLVM back end runs" at `Step::Build`, before code
  generation. This follows principle 1 of syntax-v3: a back end that cannot run a program with
  its meaning rejects it. `compiler/backend` is not touched.
- **An inherit crate builds as before under Rattle's back ends.** Its cleanup code is written
  only when the driver is asked: `rattle mir --panic unwind`.
- **A program is an unwind program** when any crate in it is in unwind mode. Only then does the
  build use the library's `--panic unwind` MIR and link the unwinder.

## 1. Where cleanup paths come from

### What the code rules out

**A new MIR statement, such as `Cleanup(protected, on_unwind)`, is ruled out by three facts.**

- 331 files under `compiler/backend` name `Statement::` variants (**read**: `grep -rl`). Their
  exhaustive matches would need a new arm, and [rattle-fork.md](rattle-fork.md) principle 1 keeps
  those files byte-identical to upstream.
- `compiler/mir/src/body.rt` proves its packed form against `Rattle.mir.specs.Internal.Shapes`
  and gives each statement a meaning in `RattleLanguage.Syntax` (**read**: the `ghost` imports and
  the `ensures` clauses of `BodyBuf`). A new variant changes the trusted semantics that the
  back-end theorem is about.
- Lexical nesting cannot express the cleanup. The set of values to drop changes when a value is
  moved inside a nested branch. A nested form then needs either a copy of the outer cleanup or a
  drop flag written on the non-panic path. Rust's own MIR builder uses a tree of drops for this
  reason, not nesting.

**Cleanup computed by `mir-llvm` is ruled out by what MIR no longer knows.**

- `Operand` is `Copy(Local)`, `Constant` or `WideConstant` (**read**:
  `compiler/mir/src/rvalue.rt`). MIR does not distinguish a move from a copy, so a back end
  cannot tell a full local from an emptied one.
- Which parts of a variable are full at each point is computed by `Flow` over the elaborator's
  draft (**read**: `compiler/elaborate/src/drops/moves.rt`, `Fullness::{Empty, Full, Either}`),
  with variables split wherever a part is moved. None of it survives lowering.
- `mir::Impl` has a trait id and no implementing type (**read**: `compiler/mir/src/item.rt`). A
  back end cannot find the `Drop` witness for a type that no bound names.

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

The functions live in a new file, `library/core/src/panicking/unwind.rt`. Each has a body
that gives the abort meaning, so the MIR is well formed and means something under the unchanged
semantics:

| Function | Body (the abort meaning) | Unwind meaning |
|---|---|---|
| `raise() -> !` | the `abort` intrinsic | start unwinding with the thread's pending payload |
| `unwound() -> bool` | `false` | whether the call just before it unwound |
| `resume() -> !` | the `abort` intrinsic | go on unwinding out of this function |
| `stuck() -> !` | the `abort` intrinsic | this site is a barrier |
| `attempt(run: fn(*mut u8), data: *mut u8) -> bool` | `run(data); false` | run it, and say whether it unwound; a panic it stops is caught |
| `caught() -> Caught` | an empty value | take the payload of the panic just caught |
| `unwinding() -> bool` | `false` | whether this thread has a panic in flight |

The rules for the form:

- **A check is legal only directly after a `Call` and directly before its `Cond`,** whose second
  body is empty. `mir-llvm` and the interpreter refuse any other use of `unwound`.
- **The destination is not written when the call unwinds.** The elaborator computes the tail with
  the destination empty and the moved arguments empty.
- **A call with no check passes unwinding through,** in a function of an unwind or inherit crate.
  The elaborator leaves the check out only when nothing is full at the call. It never decides
  that a callee cannot unwind: a generic callee is known only after monomorphization, and a
  second guess there that disagreed with `mir-llvm`'s would leave a full value with no tail.
- **A barrier site** has the check, and its tail is `Call(_, stuck, [])` then `Unreachable`.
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
- **Flavors.** A function instance's key (item id and concrete arguments, `src/terms.rs`) gains
  the caller's mode. A function of an unwind crate is always compiled in the unwind flavor, and
  one of an abort crate in the abort flavor. A function of an inherit crate takes the flavor of
  the instance that calls it directly. Reached through a table or a function pointer in an
  unwind program, it is in the unwind flavor, because there is one table per witness.
- **The abort flavor ignores checks.** `unwound` is `false`, `raise` is `@rattle_user_abort`, and
  `unwinding` is `false`. LLVM deletes the tails and the unread flags.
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

**The rule: a call site where a linear value is live is a barrier.** The elaborator writes the
barrier form when any part that is full or `Either` at the call has no `Drop` witness and is not
`Copy`.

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
file beside each crate's `.rtm`, `NAME.rtu`:

- the crate's mode;
- the checksum of the `.rtm` it belongs to;
- for each type definition, whether a value can be dropped: always, never, or when the listed
  type parameters can be. A written `impl<T: Drop> Drop for Vec<T>` gives "when parameter 0 can
  be". An impl with any bound other than `Drop` gives "never".

In a tail, the elaborator marks such a value with `Call(_, core::panicking::unwind::owed::<T>,
[])`, whose abort body is empty. `mir-llvm` reads the mark for each instance. A site whose tail
can reach an `owed` of a linear type is a barrier.

**The cost of the leak rule:** a caught panic under library generic code leaks what that code
held, such as the half-built `Vec` in `collect`. That is safe, and it is a memory leak per caught
panic that Rust does not have. Code in the Rust dialect is not affected where the dialect gives
its type parameters a `Drop` bound. It does: a dialect function drops a bare `T`, and the same
function in Rattle is refused (**checked**: `fork/dialect_parameter_drops.rs` and
`fork/rattle_parameter_is_linear.rt`; the rule is `implicit_drop` in `tests/dialect/README.md`). Milestone U10
closes the leak by passing a hidden `Drop` witness for each type parameter in unwind builds.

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
  two-phase interface, so one design covers both. The only per-target facts are the two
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
- **A barrier is lifted only by proof.** `#[unwinds]` on a function states: at each call that
  may unwind, every value a tail will drop and every value behind a `&mut` the function holds
  satisfies its type's invariant. The mark is accepted only when `compiler/proving` generates
  that goal and the goal checks (U10). Until that goal exists, the mark is refused. There is no
  audited list, and a verdict never assumes one.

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
in scope are barriers.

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
is shared by both flavors, since an abort crate and an unwind crate may share a `Mutex`. Unwind
programs are built only by the LLVM back end, which compiles the whole program, so the layout is
chosen per program. A program with no unwind crate keeps today's `Mutex<T>`, byte for byte and
instruction for instruction. In an unwind program the flag fits in the padding after the futex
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

**An unwind crate calling an abort crate.** A panic raised in the abort crate's own code, or in
library code it calls, is in the abort flavor: `raise` is `ud2` on the spot. No unwinder runs.

**Library code is compiled once per mode that calls it** (section 1, "Flavors"). So an abort
crate's functions, and the library functions they call directly, are the instructions they are
today. The exceptions are the calls an abort crate makes into an unwind crate, or through a table
or function pointer. Those become barrier `invoke`s, which add table entries and no
instructions. The cost is code size: a library function used from both modes is emitted twice.

**A table or function pointer** made anywhere refers to the unwind flavor of a library function.
A panic under such a call from an abort crate meets that crate's barrier and aborts at the panic
point.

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

`danger test` already runs every expectation with `--fine`, which gives each send and unlock its
own transition. That cross-check covers tails without change.

### Danger's own `lock`

`lock a { .. }` on a `shared` `Mutex` lowers to Rattle's own `Mutex`, which has no poison flag. In
an unwind crate, a panic inside the block unlocks and unwinds. The protected data may be half
updated, and the next thread sees it. The checker explores exactly that: the unlock is in the
panicking step, and every `invariant` is checked at the step's end. A program that needs the
data whole after a caught panic states that as an invariant.

A leveled lock is not affected. S6 forbids calling a function that is not total while one is
held, so no panic can occur under it.

### The prototype

`danger-rt` runs a model's step as a Rust closure under `catch_unwind` and reports a panic as a
failure (**read**: `crates/danger-rt/src/check.rs`, `StepPanic`). It cannot hold a thread
partway through a tail. For a file with `#![panic(unwind)]` the prototype keeps reporting every
panic as a violation and prints that caught panics are not explored. Only the fork's explorer
gives the unwind verdicts of section 8.

## 7. Release speed

**A program with no unwind crate is not changed at all.** No instance is in the unwind flavor, so
nothing may unwind, no `invoke`, personality or `uwtable` is emitted, and `unwind.c` and
libunwind are not linked. The test is that `mir-llvm emit` writes byte-identical `.ll` for every
program in `tests/programs/` and `bench/` before and after each milestone. The one difference in
such a program is data: the dialect's `Mutex<T>` may be up to 4 bytes larger (section 4).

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

**The gate** ([AGENTS.md](../AGENTS.md): release speed is never traded away): each program in
`bench/`, with `#![panic(unwind)]` added and built by the LLVM back end, runs within measurement
noise of the same program built by `rustc -O`, whose default is also to unwind. A bench that
fails the gate blocks the milestone that caused it.

## 8. Verdicts

An unwind build has a second meaning and no back-end theorem. A verdict for one says so, and says
how far the first meaning's results carry.

```
mutual_exclusion: holds                         checked, workers = 3
  meaning:    unwind (reference: MIR interpreter, compiler/interpreter)
  panics:     none reachable within these bounds
              so this run set equals the abort meaning's (Landing.antt,
              runs_agree_before_the_first_raise)
  back end:   LLVM. Trusted: mir-llvm, LLVM 19, lld, runtime.c, unwind.c, libunwind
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

**U3. The setting, the known functions, flavors and catching.** `#![panic(..)]` in
`compiler/resolve`, the driver's refusal, and the `.rtu` file with the crate's mode.
`library/core/src/panicking/unwind.rt` with abort bodies. The library's panic paths call `raise`. `catch_unwind`, `resume_unwind` and
`panic_any` are rewritten. The hook is put back. `mir-llvm` gains the item-id matches, the
flavor in the instance key and the may-unwind fixpoint.
*Done when:*
- `tests/programs/unwind_catch.rs` (a panic caught across frames that hold nothing to drop)
  prints the same lines as the same file built by `rustc`;
- every existing program's `.ll` is byte-identical to before;
- `differential.sh` still reports 0 disagreements;
- the library's MIR under Rattle's back ends passes the upstream tests;
- `rattle build` on a crate with `#![panic(unwind)]` fails with the message of "The setting".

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
drop facts in the `.rtu` file. `owed` in tails.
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
matches its disassembly in a program with no unwind crate, except at barrier call sites.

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
generic code drops and does not leak. A proof goal in `compiler/proving` for `#[unwinds]`, and
the marks it admits on the library, starting with `Vec`'s `push`, `extend` and `retain` and
`sort_by`. `extern "C-unwind"`, after the C ABI path.
*Done when:* `unwind_generic.rs` shows the `String` key's destructor running and `rustc` agrees,
the goal refuses a deliberately broken `#[unwinds]` (a `set_len` before a call that may panic),
and the `sort_by` and `retain` programs of U6 now print what `rustc` prints.

**When U9 is done,** S8 and the unwinding row of the ledger in [syntax-v3.md](syntax-v3.md),
"Panics and aborts" in [llvm-backend.md](llvm-backend.md), the unwinding row in
[rattle-fork.md](rattle-fork.md) and "Against Rust" in [power.md](power.md) state the new
standing.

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
5. **Two flavors of library code** double part of the binary in a mixed program. If that costs
   speed through the instruction cache, U8 will show it.
6. **How the library changes without changing a no-unwind program.** Section 7 promises
   byte-identical IR for a program with no unwind crate, which uses the library's abort-mode MIR.
   But U3 changes code that every program reaches: `core::panicking::report` and
   `std::rt::end_in_panic` must call `raise`, and `std::panic::hook::report` must put the hook
   back instead of forgetting it. Rattle allows no condition but `test` in a file that can hold
   AnTT (`compiler/syntax/expand/src/conditions.rt`, `allows_any`), so the library has no
   compile-time switch, and any such edit changes the abort-mode MIR and every program's IR.
   The ways out:
   - **`cfg(panic = "unwind")` in library files.** Abort-mode MIR stays today's byte for byte,
     and `rattle mir --panic unwind` sees the unwind code. The rule behind `allows_any` is that
     proofs see all code, so the library is then proved twice, once per mode, which doubles
     Bazel's proof time for the library.
   - **`mir-llvm` substitutes by path,** in the unwind flavor only: the abort in `report` and
     `end_in_panic` becomes `raise`, and the hook's `forget` becomes the put-back. No library
     change, and the IR of a no-unwind program cannot move. It is a trusted rewrite of named
     functions that no proof sees.
   - **Accept a changed panic path** in no-unwind programs, cold code only, and gate on
     `bench-quiet.sh` and the disassembly of hot functions instead of byte-identical IR.
7. **A proc's panic.** `#[may_panic]` and `panicked(..)` are new words in the grammar. They need
   the parser work that every contextual word needs ([rattle-fork.md](rattle-fork.md), F1).
