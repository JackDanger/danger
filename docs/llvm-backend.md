# The LLVM back end

Danger has two back ends over one MIR. Rattle's own back end (dev and O3) is for the edit loop.
LLVM is for the speed of pure Rust and for AArch64. This note says how MIR maps to LLVM IR, what
the first working version does, what it measured, and what still needs the proof track.

Paths below are in the fork (`github.com/JackDanger/danger-rattle`, branch `danger`) under
`rattle/` unless they start with `docs/`, `bench/` or `proofs/`, which are in this repo.

## Where it lives and why

The back end is a separate Rust tool, `tools/mir-llvm`. It reads the `.rtm` files that
`rattle mir` writes and prints an LLVM module. `compile.sh` runs it, then `clang-19` and `lld`.

It is not yet Rattle code in `compiler/llvm`, for three reasons:

- A change to the tool rebuilds in seconds. A change to the compiler is a 17-minute bootstrap.
- `compiler/backend` stays byte-identical to upstream, and the build host's shared checkout is
  never touched.
- The tool reads MIR through the same serialized form that `rattle interpret` reads
  (`compiler/cli/src/mir_file.rt`). So it sees exactly what Rattle's back ends see, with no
  in-memory shortcut.

Porting it into `compiler/llvm` as Rattle, so that it can carry contracts, is the step after the
spike. The Rust version is the reference to port from.

Files:

| File | Role |
|---|---|
| `tools/mir-llvm/src/decode.rs` | `.rtm` reader: header, versions, limits, payload, checksum, packed `Unit` |
| `tools/mir-llvm/src/mir.rs` | Rust mirror of `compiler/mir/src/{body,rvalue,ty,operator,item,generics}.rt` |
| `tools/mir-llvm/src/terms.rs` | interned concrete types, generic-term evaluation, impl and method resolution |
| `tools/mir-llvm/src/layout.rs` | port of `compiler/backend/abi/layout` including `src/third_party/enum_layout` |
| `tools/mir-llvm/src/emit.rs` | monomorphizing emitter: statements, rvalues, intrinsics, statics, tables |
| `tools/mir-llvm/src/target.rs`, `system_calls.rs` | x86-64 and AArch64 triples, datalayouts, syscall numbers |
| `tools/mir-llvm/runtime/runtime.c` | freestanding runtime: `_start`, syscalls, threads, futex, TLS, aborts |
| `tools/mir-llvm/differential.sh`, `tests/programs/` | differential tests |

## Pipeline

```
rattle mir  (per crate: core os access heap global alloc std, then the program)  ->  *.rtm
mir-llvm emit --crate NAME --target x86_64|aarch64  ->  prog.ll
clang-19 -O3 -march=x86-64-v3|armv8.2-a -c prog.ll; clang-19 -O2 -ffreestanding runtime.c
ld.lld -static -nostdlib  ->  executable
```

The whole program, std included, is compiled from MIR every time. On the queue benchmark that is
880 functions and 57,047 lines of IR. Emission takes 84 ms and `clang -O3` takes 1.07 s.

## Types and layout

Layout is not LLVM's. `layout.rs` ports Rattle's algorithm, so that every value has the same
bytes, size, alignment and niches as under Rattle's back end. Statics, tables and
`size_of`/`align_of` then agree, and so do enum tags written by one function and read by
another.

The port covers:

- scalars, including the `bool` niche 2..255 and the `NonNull` niche {0}
- field order from `repr.orders`
- the best-niche choice
- for enums, tag-in-front against tag-in-niche (`arrange.rt`, `plan.rt`, `niches.rt`, `gaps.rt`,
  `tags.rt`), with `valid` and `hides_niche`

LLVM sees memory only as bytes plus offsets. Every MIR local is an `alloca` of its Rattle size and
alignment, and field access is pointer arithmetic plus a typed load or store. LLVM's struct types
are never used, so LLVM cannot pick a different layout. `SROA` and `mem2reg` turn the allocas
back into registers. A `bool` is `i1` in registers and `i8` in memory. Enum tags are read and
written with Rattle's tag plan, including niche-encoded tags.

**Open question for the proof track.** The emitter adds no `inbounds`. Each attribute is a claim
that some MIR fault can't happen, so each needs a lemma tying it to `logic/semantics`. Two cases are
added:

- `nsw` and `nuw` (see "Checked arithmetic")
- `noalias` on slice parameters (see "Calls and ABI"), which rests on Rust's aliasing rules rather
  than on MIR's semantics

## Calls and ABI

Inside the program, the LLVM back end uses its own calling convention. Rattle's native ABI uses
reserved registers: r14 holds the thread-local offset and r15 the stack limit (see
`compiler/backend/x86`). It only has to be consistent within one back end, because a program is
compiled whole by exactly one back end, std included. So the LLVM path does not reproduce it.

- **Scalars** are passed and returned by value.
- **Slices** (`core::slice::RefSlice<T>` and `MutSlice<T>`) are passed as rustc passes them: the
  start as a `ptr`, then the length as an `i64`.
- **Other aggregates** are passed by pointer to a caller-owned copy and returned through an `sret`
  pointer.
- **Unit and zero-sized values** are dropped from signatures.

Every function is `nounwind`, since a Rattle panic aborts and nothing unwinds. That matches rustc
with `panic=abort`.

**`noalias`, following Rust's rules.** A slice's start pointer gets the attributes rustc gives it:

| Parameter | Attributes |
|---|---|
| `&mut [T]` | `noalias nonnull noundef align(T)` |
| `&[T]`, where `T` holds no `UnsafeCell` outside its pointers (Rust's `Freeze`) | `noalias readonly nonnull noundef align(T)` |
| `&[T]` otherwise | `nonnull noundef align(T)` |

The emitter decides `Freeze` per monomorphized instance, by walking the concrete type for
`core::cell::UnsafeCell`, through which Rattle's `Cell`, `RefCell` and atomics all go.
`mir-llvm emit --no-alias-attributes` (and `compile.sh --no-alias-attributes`) leaves them off,
for measurement.

**The price:** `unsafe` code must obey Rust's aliasing rules (Tree Borrows). Code that writes
through a `&[T]`, or reaches a `&mut [T]`'s elements through another pointer during the call, is
undefined behavior on this path. MIR's semantics does not forbid it, and neither the interpreter,
the checker nor Rattle's back end detects it. Rattle's standard library was written against
Rattle's model, not Tree Borrows. So its `unsafe` code is checked for this only by the
differential tests. **Open item for the proof track:** state Tree Borrows' rule for function
arguments as a MIR-level obligation on `unsafe` code, and prove the library meets it, or find
where it does not.

**Thin references get no attributes yet.** MIR erases `&T` and `&mut T` to `NonNull` before the
emitter sees them (`compiler/lower/src/erasure/forms.rt`). A new field in `mir::Function` would
carry the reference kind. But it would change the struct literals in `compiler/backend`'s own
tests, which must stay byte-identical. The prover crates build `Function`s too. The way through
is a side file that `rattle mir` writes beside the `.rtm`, giving each parameter's reference
kind and pointee type. None of the benchmarks below passes a thin reference where aliasing
matters.

The C ABI appears only at the runtime edge (`runtime.c`), which uses plain C signatures.
`CFunctionPointer` and foreign calls are not supported yet. Supporting them means emitting the
target's C convention for those calls only.

## Generics: monomorphization and closed-world dispatch

Generics are monomorphized from `main`. A function instance is keyed by its item id and concrete
arguments, and a worklist emits each instance once. Witnesses resolve as in the interpreter:

- `Impl(id, args)` instantiates the impl.
- `Method` picks `methods[index]` with the method's arguments in the impl's environment plus the
  call site's arguments.
- `Part(w, i)` is `impl.parts[i]`.
- `Apply` appends arguments.

`dyn` calls go through tables. A table global is `{size, align}`, one per concrete witness. A
call through a table becomes a call to a dispatcher that compares the table pointer with every
table the program creates and calls the matching instance. `size_of_val` on a `dyn` part works the
same way (`@table.part.N.size`). Dispatchers are computed to a fixpoint, because a dispatched
callee can create new tables. LLVM then inlines and devirtualizes them freely.

Tables are compared by pointer. `IsSame` on two tables (as in `core::any` downcasts) is `icmp eq
ptr`, since there is one global per concrete witness. `TablePart` from a runtime table goes
through `@table.part.N.table`, which maps each table to its part's table.

`WithWitness` (opening a `dyn` value's table, as in upcasts and opened boxes) emits its body once
per table of that trait the program creates, and selects by table pointer. Another table can
appear after a function that opens one has been emitted. Such functions are re-emitted until the
set of tables stops growing.

**Open questions for the proof track:**

1. Closed-world dispatch, table identity by pointer and `WithWitness` by enumeration are sound
   only if every table a program can reach is created by code the emitter saw. That holds for a whole-program static link with no dynamic loading. It needs
   stating as a theorem before plugins or `dlopen` exist.
2. Polymorphic recursion would make the monomorphizer loop. Rattle's own back end must already
   rule it out somewhere. Find where, and make the LLVM path rely on the same check rather than a
   depth limit.

## Control flow

MIR is structured. `Block`, `Loop`, `Cond`, `Switch` and `Exit(n)` become LLVM basic blocks:

- `Exit(n)` counts enclosing `Block` and `Loop` scopes only, as in
  `compiler/interpreter/src/denotation/frame.rt`.
- Exiting to a `Loop` branches to its head. Exiting to a `Block` branches to its end.
- `Switch` becomes `switch`.
- `Unreachable` becomes `llvm.trap`, not `unreachable`. MIR's `Unreachable` is a statement the
  front end believes is dead, not a proof obligation LLVM may exploit. Narrowing this is another
  lemma-gated optimization.

## Checked arithmetic

In MIR, `Strict` overflow, division by zero, oversized shifts and lossy strict casts are faults,
that is, undefined behavior (`logic/semantics`). Checks exist only as explicit MIR that the front
end writes. The Rust dialect turns `checked_operations` on
(`compiler/elaborate/src/walk/operations.rt`), which emits a compare and a call to
`core::panicking::failed_operator`, then `Abort(UserAbort)`. The LLVM path translates those
checks like any other code.

Strict `add`, `sub` and `mul` carry `nuw` (unsigned) or `nsw` (signed). Operators.antt
(`logic/semantics/language/src/Operators.antt`) says a strict operator "is undefined if an integer
overflows", and `int_result` gives the exact result for `Strict`. So overflow there is already
undefined in MIR, and the flag states the same fact to LLVM. Strict `shl` gets no flag: the
semantics checks only the shift amount and then wraps. Division and remainder become plain `sdiv`,
`udiv`, `srem` and `urem`, whose zero-divisor UB matches MIR's fault, and the dialect's check comes
first. Saturating and truncating casts are emitted explicitly. `BlackBox` is an empty `asm` with
a memory clobber. `mir-llvm emit --no-overflow-flags` (and `compile.sh --no-overflow-flags`)
drops the flags for measurement.

**Open lemmas for the proof track** (each one justifies an attribute the emitter adds):

1. *Strict add, sub and mul:* if a MIR program has no fault, then no `Strict` add, sub or mul in it
   overflows. So `nuw`/`nsw` never makes a poison value that a faultless MIR run would not have.
   It is stated in `Operators.antt`, but the claim that an LLVM poison value corresponds to a MIR
   fault is only argued. It should be a theorem about the translation.
2. *Not done, candidate:* strict casts that would change the number are faults too, so `trunc nuw`
   and `trunc nsw` would be justified on the same grounds. They are not emitted yet.
3. *Not done:* `llvm.assume` from range facts. No lemma yet gives a range LLVM cannot already see.

**Release builds wrap, as Rust's do.** In a crate built with `--no-debug-assertions`, which
`danger build --release` passes, the fork's elaborator
(`compiler/elaborate/src/emit/arithmetic.rt`) emits the Rust dialect's checked `+`, `-` and `*`
as the wrapping intrinsics. It takes `<<` and `>>` amounts modulo the width, and keeps the checks
on `/`, `%` and indices, as rustc does. The LLVM path and Rattle O3 compile that same MIR. Before
this, every build kept the checks. In `bench/collatz.rs` LLVM's optimizer removed none of the
four checks in the hot loop, and checked collatz ran 1.52 times as long as under `rustc -O`. The
`nsw`/`nuw` flags made no measurable difference there.

## Runtime and the `os` layer

`runtime/runtime.c` is freestanding: no libc and no comments. It provides:

- `_start`, which fills `input_bounds` from the initial stack in the layout of
  `compiler/backend/runtime/src/inputs.rt`, sets up thread-local storage, ignores `SIGPIPE`, runs
  main and calls `exit_group`
- raw syscalls (`syscall` on x86-64, `svc #0` on AArch64)
- `memcpy`, `memmove`, `memset`, `memcmp`, `bcmp`
- page mapping, and futex wait/wake (`Wait` with timeout 0 yields)
- threads: `clone` with `CLONE_VM|FS|FILES|SIGHAND|THREAD|SYSVSEM|SETTLS`, an 8 MiB default
  stack, and a fresh zeroed TLS block

TLS is a self-pointer block, reached through `%fs` on x86-64 and `tpidr_el0` on AArch64.

MIR names system calls by string. `system_calls.rs` is generated by `generate_system_calls.py`
from `compiler/backend/runtime/src/calls.rt` plus the kernel's `unistd_64.h` for both
architectures, and covers 301 calls. 29 calls exist on x86-64 only (`open`, `fork`, `pipe`,
`stat`, ...). On AArch64, a function that names one becomes a stub. The build lists it, and it
exits 125 if reached, so no call is silently remapped. Numbers 424 and up are shared by both architectures. The `report`
pseudo-call becomes `write(2, ...)`.

## Panics and aborts

The runtime prints nothing. Panic text comes from the library through `report`. Exit statuses
match Rattle's:

| Abort | Rattle | LLVM, x86-64 | LLVM, AArch64 | Status |
|---|---|---|---|---|
| `UserAbort` | `ud2` | `ud2` | `udf #0` | SIGILL, 132 |
| stack, heap, type or table overflow | `int3; ud2` | `int3; ud2` | `brk #0` | SIGTRAP, 133 |

`tests/programs/overflow.rs` panics with the same message and status 132 under all five
runners.

**Stack overflow exits 133, as in Rattle.** Rattle compares the stack limit in every prologue.
The LLVM path uses guard pages and a signal handler instead:

- Every thread's stack, main's included, is an `mmap` with a 64 KiB `PROT_NONE` guard below it.
  `_start` switches main onto an 8 MiB stack of its own, so the runtime knows main's guard too.
- Every emitted function has `"probe-stack"="inline-asm"`. Running `llc-19` on a 160 KB frame
  shows it touches each 4 KiB page in order on both targets. So no frame can step over the guard.
- A `SIGSEGV` handler runs on a per-thread 64 KiB `sigaltstack`. If the fault address lies in the
  thread's guard (kept in TLS), it executes `int3; ud2` (`brk #0` on AArch64), which gives 133.
  Any other fault restores the default action and returns, so an ordinary segfault still exits 139.

`tests/programs/stack_main.rs` (deep recursion on main) and `stack_thread.rs` (160 KB frames on
spawned threads) exit 133 under Rattle dev, Rattle O3 and LLVM on both targets. A hand-written
store to address 8 still exits 139 on both targets.

**Open question for the proof track:** Rattle's abort happens before the frame that would
overflow. The LLVM one happens at the first probe into the guard. Both are a `StackOverflow`
abort with no observable output in between, so the visible behavior is the same. The claim to state
is that no store between the last checked point and the probe can be observed.

## Atomics

MIR has two orderings, `AcquireRelease` and `SeqCst` (`compiler/mir/src/operator.rt`). The
library lowers Rust's `Relaxed`, `Acquire`, `Release` and `AcqRel` to `AcquireRelease`
(`library/core/src/sync/atomic.rt`: "every read acquires and every write releases").

| MIR | LLVM |
|---|---|
| `AcquireRelease` load | `acquire` |
| `AcquireRelease` store | `release` |
| `AcquireRelease` read-modify-write | `acq_rel` |
| `AcquireRelease` compare-exchange | `acq_rel` / `acquire` |
| `SeqCst` (all of the above) | `seq_cst` |

`Fence` becomes `fence seq_cst`.

Danger's planned `relaxed` (syntax-v3 "What the LLVM path must guarantee") will be the first
ordering weaker than acquire. On AArch64 it must be emitted as `acquire`, because Danger's model
forbids load buffering (`proofs/src/LoadBuffering.antt`). The tool's outside behavior was checked
by running `llc-19`:

| | x86-64 | AArch64 |
|---|---|---|
| `monotonic` load | `movq` | `ldr` |
| `acquire` load | `movq` | `ldar` (`ldapr` with `+rcpc`) |
| `seq_cst` load | `movq` | `ldar` |
| `monotonic` store | `movq` | `str` |
| `release` store | `movq` | `stlr` |
| `seq_cst` store | `xchgq` | `stlr` |

So `relaxed` as `acquire` costs nothing on x86-64 and one `ldar` or `ldapr` per load on AArch64.
LLVM `monotonic` would allow exactly the load-buffering outcome that `LoadBuffering.antt`
forbids.

**Fences as swaps: settled by an emitter rule.** Core implements a `SeqCst` fence as a `SeqCst`
swap on a fresh local `AtomicU32` (`library/core/src/sync/atomic.rt`, `fence`). In Rattle's model
(`logic/semantics/machine/src/World.antt`) that is exactly a fence. A `SeqCst` read learns the
global fenced view and a `SeqCst` write publishes the thread's view, whatever the address. In
LLVM's (C++) model an RMW on a non-escaping `alloca` orders nothing, and LLVM may delete it.
`opt-19 -O3` and `llc-19` keep it today, but that is not a guarantee.

So when the emitter compiles `core::sync::atomic::fence` itself, it emits `fence seq_cst` where
the swap's storage opens. The swap stays, and the fence is what LLVM must respect. The binary of
`tests/programs/store_buffering.rs` has the two `mfence`s. That program runs 20,000
store-buffering rounds with `fence(SeqCst)` between the store and the load. Every runner sees 0
rounds where both threads read stale values. With the fences deleted, LLVM saw 6 such rounds and
Rattle O3 saw 104, so the test does detect a missing fence.

Adding a fence after every `SeqCst` RMW was rejected. It costs an `mfence` or `dmb` on every
`SeqCst` operation, and only the library's fence pattern needs it.

**Open question for the proof track:** the rule keys on the function's item id. A user `SeqCst`
RMW on a non-escaping local is also a fence in Rattle's model and is not fenced on the LLVM path.
Either prove that such an RMW only matters through `core`'s `fence`, or have the front end reject
or flag it.

## Debug information

MIR carries no spans. `compiler/mir/src/body.rt` has no location field, and the `.rtm` format
has none. Panic locations survive because elaboration bakes `file:line:col` into the panic
message as data. So the LLVM build prints the same location as Rattle's.

DWARF line tables would need MIR to carry spans. That is a MIR change, which affects both back
ends and the interpreter's checksum, so the spike emits no debug info.

## Differential tests

`tools/mir-llvm/differential.sh` runs each program in `tools/mir-llvm/tests/programs/` through:

- Rattle dev
- Rattle O3
- the MIR interpreter
- LLVM on x86-64
- LLVM on AArch64 under `qemu-aarch64`

It compares stdout and exit status against Rattle dev. An interpreter that runs out of steps or
time counts as skipped.

| Program | Covers |
|---|---|
| `sum.rt` | Rattle-native loops and calls |
| `shapes.rs` | structs, enums with niches, traits, generics, `Box<dyn>`, `Result`, `format!`, `u128`, casts |
| `collections.rs` | `Vec`, sort/dedup, closures, `HashMap` (SIMD probe groups), strings, `to_uppercase`, nested `Vec` |
| `threads.rs` | `thread::spawn`, `join`, `Arc`, `Mutex`, `fetch_add`, `fetch_max`, `compare_exchange`, spin-wait |
| `overflow.rs` | the overflow check panics: same text, status 132 |
| `mpmc.rs` | `bench/mpmc_handwritten.rs` unmodified |
| `stack_main.rs`, `stack_thread.rs` | stack overflow on main and on spawned threads: 133 |
| `store_buffering.rs` | `fence(SeqCst)` forbids the store-buffering outcome |
| `floats.rs` | `%` on `f64` and `f32` (signs, subnormals, huge quotients, NaN, zero divisor), NaN `min`/`max` |

Two bulk runs use the same harness:

- **The dialect's 92 `program_tests`** (coroutines, `async`, `dyn`, `Any` downcasts, upcasts,
  `impl Trait`, closures, collections), together with the 10 programs above: 0 disagreements. The
  interpreter runs out of steps on `tree_model` and `mpmc` and times out on `stack_thread`, so it is
  skipped for those three.
- **Rattle's 16 `tests/library/simd` programs** (every `std::simd` method, both shuffles, swizzles,
  masked and gathered memory access, casts and float lanes): 0 disagreements.

Some MIR constructs come only from compiler internals, and no source program reaches them:
`BitDeposit`, `BitExtract`, both carry-less multiplies, `MaskedLoad`, `MaskedStore`, `Gather`,
`Scatter`, block `Swizzle`, `ShuffleBy`, `GetLane`, `SetLane` and the SHA-256 steps. `std::simd`'s
`load_select` and `gather_or` are scalar loops in the library. For these, `mir-llvm` has an
encoder (`src/encode.rs`) that writes `.rtm` files. It reproduces all 18,378 library functions
byte for byte, with matching checksums. `mir-llvm ops-test` builds one function that uses each
construct on chosen inputs and prints the results. `ops_test.sh` runs it under the interpreter
and under LLVM on both targets, and all three print the same 359 bytes.

Every MIR statement and operation kind now compiles, and no program in any of these runs reaches
a stub. Stubs (exit 125, listed at build time) remain for three shapes that no program
produces:

- a direct call whose generic argument is read from a runtime table
- a trait constant read through a runtime table
- an x86-only syscall reached on AArch64

The first two would compile like `WithWitness`, as one arm for each table.

How each construct is lowered:

- **Coroutines:** a `Resume` entry loads the tag and `switch`es to the matching `Label`'s block.
  The default is a user abort, as in the interpreter.
- **Vector operations** compile lane by lane as scalar code. LLVM's SLP vectorizer may or may not
  re-vectorize them, and that is not checked.
- **Bit operations and the SHA-256 steps** are runtime functions written from the interpreter's
  definitions.
- **Float remainder** is `frem`, which on these targets calls the runtime's `fmod`/`fmodf`: exact,
  as Rust's `%` is.
- **Float `min` and `max`** follow the interpreter's NaN rule, `if x.is_nan() || y < x { y } else
  { x }`. The first version used LLVM's `minnum`, which differs when the first argument is not NaN
  and the second is.

**Not covered: calls through `extern "C" fn` pointers.** A `CFunctionPointer` compiles to the
Rattle function's own address, and an indirect C call uses the internal calling convention. That
is right only while both ends are Rattle code. No back end can run a program that calls one:
Rattle dev requires an `--image`, O3 refuses ("a proved program has no foreign code"), and the
interpreter faults. So there is no differential test for it. Real C interop needs the C ABI on
both ends.

## Benchmarks

Each benchmark source is compiled unchanged by all the builds, since Rattle reads `.rs` as its
Rust dialect. Every build of a benchmark prints byte-identical output. So do the AArch64 LLVM builds
under `qemu-aarch64`, which serve as correctness checks only; qemu times are not measured.

Setup:

- The host is an i9-14900K, shared with other guests, which mixes performance and efficiency
  cores. The same binary runs about 1.5 times slower on an efficiency core. So every run is pinned
  to the container's performance cores with `taskset`.
- 11 interleaved rounds, giving medians. Wall time is taken from the program's own `Instant`.
- Every build targets `x86-64-v3`: LLVM with `-march`, rustc with `-C target-cpu`, so both may
  use AVX2. `danger build --target-cpu NAME` passes the same choice to every back end.
- "Release" is what `danger build --release` builds: overflow wraps (`--no-debug-assertions` for
  Rattle, `-C overflow-checks=off` for rustc) and bounds checks stay.

| Benchmark | Rattle O3 release | LLVM release | LLVM release, no `noalias` | LLVM, checks on | `rustc -O` | `rustc -O`, checks on |
|---|---|---|---|---|---|---|
| `collatz.rs` | 427 ms | **376 ms** | 377 ms | 797 ms* | 402 ms | 621 ms |
| `collatz_wrapping.rs` | 426 ms | **376 ms** | 376 ms | 376 ms | 404 ms | 402 ms |
| `sieve_matmul.rs` | 66.6 ms | 55.3 ms | 56.0 ms | 56.1 ms | **54.7 ms** | 57.9 ms |
| `alias_kernel.rs` | 321 ms | **191 ms** | 195 ms | 192 ms | 204 ms | 205 ms |
| `mpmc_handwritten.rs` | 555 ms† | **536 ms**† | 566 ms† | 576 ms† | 574 ms† | 561 ms† |

\* Checked collatz is sensitive to code placement: two builds with identical instructions, 16 bytes
apart, ran in 614 and 779 ms. Treat about ±25% on a tight loop as placement noise on this CPU.

† The queue is bound by contention, with runs from 467 to 662 ms. It does not discriminate between
back ends.

`alias_kernel.rs` passes `&mut [u32]` and `&[u32]` slices to two `#[inline(never)]` kernels.
The parameters carry `noalias` and `noalias readonly` in the IR, and they are worth 2% here.
Without them LLVM still leads rustc. Why it leads is not yet examined.

`sieve_matmul.rs` prints its two phases (performance core, 5 runs):

| | sieve to 20,000,000 | 256×256 `u32` matmul ×4 |
|---|---|---|
| LLVM release | 49 to 55 ms | 3.7 to 5.2 ms |
| `rustc -O` | 48 to 51 ms | 4.0 to 5.7 ms |

LLVM vectorizes the multiply (`vpmulld`) and wins it. The sieve keeps a bounds check in its inner
loop that rustc's loop lacks. `vec![false; 20_000_001]` is 20 MB, so `std::vec::from_zero` takes
its `heap::has_kept` branch at run time, and LLVM no longer sees the length as the constant it
is. A higher inline threshold (500, 1000, 3000) does not remove it. Across 21 interleaved runs
measuring CPU time, the whole benchmark takes 55.1 ms under LLVM and 54.4 ms under rustc. That
is the one place left where `rustc -O` is ahead (see Next).

Compile times for collatz, measured once: `mir-llvm emit` 84 ms, `clang -O3` 1,071 ms, Rattle O3
127 ms, Rattle dev 22 ms, `rustc -O` 183 ms for collatz. Binary sizes: LLVM 76 KB, Rattle O3
185 KB, rustc 4.5 MB (std linked statically, unstripped).

## Asked by the Danger front end

What the prototype's native output (`danger build --backend llvm`) needed from `tools/mir-llvm`:

- **128-bit division and remainder.** `udiv`, `urem`, `sdiv` and `srem` on `i128` become calls to
  compiler-rt's `__udivti3`, `__umodti3`, `__divti3` and `__modti3`. `runtime.c` now defines all
  four, on both targets. `tests/programs/floats.rs` reaches the unsigned pair through std's float
  formatting. The signed pair has no differential program yet. `danger-rt`'s `choose_range` can
  drop its 64-bit workaround.

## What is trusted

The table in syntax-v3 ("What is trusted") gains these rows for the LLVM path. None of them is
proved.

| Component | Size | Why it is trusted |
|---|---|---|
| `mir-llvm` (decoder, layout port, emitter) | ~5,450 lines of Rust | translation from MIR to LLVM IR; checked only by differential tests |
| `mir-llvm` encoder and ops test | ~1,100 lines of Rust | test-only; trusted to build the MIR the ops test means (the round trip checks the encoder) |
| LLVM 19 (`opt`, `llc` via clang) | | optimizer and code generator |
| `ld.lld` | | linker |
| `wrapping_overflow` in the fork's elaborator | ~90 lines of Rattle | release overflow wraps; `emit/arithmetic.rt` writes the wrapping intrinsics in place of a checked operator. Its contracts are copied from the checked forms, but the bootstrap from the seed checks no theorems, so they are not yet checked |
| `noalias`, `readonly` and `align` on slice parameters | ~120 lines of Rust | correct only for programs that obey Rust's aliasing rules (Tree Borrows) |
| `runtime.c` | ~600 lines of C | syscalls, threads, futex, TLS, guard pages and the overflow handler, `fmod`, 128-bit division, bit operations and SHA-256 steps, outside `logic/semantics` |
| `qemu-aarch64` | | AArch64 evidence so far comes from emulation, not hardware |
| kernel syscall tables | | `system_calls.rs` is generated from the host's headers |

The layout port is the riskiest piece: a mismatch would corrupt data silently. The differential
tests exercise it through niche-tagged enums, `Option<&T>`, `Result` and `HashMap`. It should get
its own test, comparing `size_of` and tag placement for every type in std against
`compiler/backend/abi/layout`.

## Next

1. **Proofs for the open items above:** poison is a fault (`nsw`/`nuw`), the stack-overflow
   abort point, closed-world tables, and user `SeqCst` RMWs on local memory.
2. **Port the tool into the fork as `compiler/llvm`, in Rattle,** behind a `rattle llvm` step,
   keeping this Rust version as the oracle until they agree.
3. **The sieve's bounds check.** `std::vec::from_zero` should return its length on a path LLVM
   can fold, so a `vec![x; N]` keeps the constant `N`. That is a library change and needs a
   trusted rebuild. It is the one benchmark where `rustc -O` still leads.
4. **The last two table shapes** (generic arguments and constants read from a runtime table) and a
   C-ABI `extern "C"` path.
5. **Danger `relaxed`:** once MIR has it, emit `monotonic` on x86-64 and `acquire` on AArch64,
   with the `llc` table above as a regression test.
6. **A layout test** that compares `size_of` and tag placement for every std type against
   `compiler/backend/abi/layout`.
7. **Real AArch64 hardware** for timing. qemu gives correctness, not speed.
8. **`noalias` on thin references.** MIR erases `&T` and `&mut T` to `NonNull`, so only slices,
   whose named types survive, get the attributes. `rattle mir` should write a side file naming
   the reference parameters, rather than adding a field to `mir::Function` in the backend.
9. **PGO is not cheap.** compiler-rt's profile runtime needs libc, and the runtime is
   freestanding. It needs a freestanding profile writer first.
10. **128-bit `+`, `-` and `*` still panic on overflow in release.** They call library methods,
   which Rust's rule allows, but rustc wraps them.
