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

**Open question for the proof track.** The emitter adds no `nsw`, `nuw`, `inbounds`, `noalias`
or `nonnull`. Each would let LLVM optimize more. Each is also a claim that some MIR fault can't
happen, so each needs a lemma tying it to `logic/semantics` before it is added.

## Calls and ABI

Inside the program, the LLVM back end uses its own calling convention. Rattle's native ABI uses
reserved registers: r14 holds the thread-local offset and r15 the stack limit (see
`compiler/backend/x86`). It only has to be consistent within one back end, because a program is
compiled whole by exactly one back end, std included. So the LLVM path does not reproduce it.

- **Scalars** are passed and returned by value.
- **Aggregates** are passed by pointer to a caller-owned copy and returned through an `sret`
  pointer.
- **Unit and zero-sized values** are dropped from signatures.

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

`WithWitness` is not handled. It occurs nowhere in std, core or the test programs.

**Open questions for the proof track:**

1. Closed-world dispatch is sound only if every table a program can reach is created by code the
   emitter saw. That holds for a whole-program static link with no dynamic loading. It needs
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

Strict operators themselves are emitted as plain `add`, `sub` and `mul` with no `nsw` or `nuw`,
so the spike never adds UB that MIR lacks. Division and remainder become plain `sdiv`,
`udiv`, `srem` and `urem`. LLVM's UB on a zero divisor matches MIR's fault there, and the
dialect's check precedes them. Saturating and truncating casts are emitted explicitly. `BlackBox` is an empty
`asm` with a memory clobber.

Checks are the language, not the back end. `bench/collatz.rs` runs in 417 ms under `rustc -O` and
in 612 ms under `rustc -O -C overflow-checks=on`. LLVM from MIR runs it in 610 ms and Rattle O3 in
631 ms. The whole gap to `rustc -O` is the dialect's always-on checks.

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

**Known gap: stack overflow.** Rattle checks the stack limit (r15) in every prologue, so a
too-deep recursion is a clean `StackOverflow` abort (133). The LLVM path has no probe yet. Main
thread recursion hits the kernel guard page and exits with SIGSEGV (139). This was measured with a
deep-recursion program: Rattle exited 133 and LLVM exited 139. Spawned threads in the spike have
no guard page, so an overflow there corrupts memory.

The fix is a prologue compare against a stack limit kept in TLS, aborting like Rattle. Use
`-fstack-clash-protection`-style probing for large frames, and give thread stacks guard pages.
This must land before LLVM builds are trusted for anything that recurses.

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

**Open question for the proof track: fences as swaps.** Core implements a `SeqCst` fence as a
`SeqCst` swap on a fresh local `AtomicU32` (`library/core/src/sync/atomic.rt`, `fence`). That
acts as a fence in Rattle's memory model. In LLVM's (C++) model, an RMW on a non-escaping
`alloca` orders nothing, and LLVM may delete it. `opt-19 -O3` and `llc-19` were run on that
pattern: today they keep the swap (`xchgl` on x86-64, `ldaxr`/`stlxr` on AArch64). That is
current behavior, not a guarantee. Before LLVM builds are trusted, either:

- core's `fence` uses the `Fence` intrinsic, or
- the emitter adds `fence seq_cst` after every `SeqCst` RMW whose address does not escape.

Choosing between them needs a statement of what Rattle's model promises for that swap.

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

It compares stdout and exit status against Rattle dev, and the interpreter's step limit counts as
skipped. Current result: 6 programs and 0 LLVM disagreements.

| Program | Covers |
|---|---|
| `sum.rt` | Rattle-native loops and calls |
| `shapes.rs` | structs, enums with niches, traits, generics, `Box<dyn>`, `Result`, `format!`, `u128`, casts |
| `collections.rs` | `Vec`, sort/dedup, closures, `HashMap` (SIMD probe groups), strings, `to_uppercase`, nested `Vec` |
| `threads.rs` | `thread::spawn`, `join`, `Arc`, `Mutex`, `fetch_add`, `fetch_max`, `compare_exchange`, spin-wait |
| `overflow.rs` | the overflow check panics: same text, status 132 |
| `mpmc.rs` | `bench/mpmc_handwritten.rs` unmodified |

Constructs that are not compiled yet become stubs that exit 125 with a message if they are
reached. Every build lists them, so a stub can never pass silently. Current stubs:

- `Label`, which coroutines use
- `CFunctionPointer`
- `BitDeposit` and `BitExtract`
- carry-less multiply
- floating-point remainder
- the vector operations `Fold`, `Gather`, `Scatter`, `MaskedLoad`, `MaskedStore`, `Swizzle`,
  `ShuffleBy` and the SHA-256 ones

The vector operations used by std's string, slice and hash-table paths compile lane by lane, as
scalar code. Whether LLVM's SLP vectorizer turns them back into vector instructions is not
checked yet. Vector ops are the main remaining gap: std and core mention `Simd` types in 1,634
places.

## Benchmark: the F2 gate

The gate compares the MPMC queue, `bench/mpmc_handwritten.rs`, across three compilers. The same
source file is compiled by all three, since Rattle reads `.rs` as its Rust dialect. The checksum
of all 4,000,000 items (2004000002000000) is identical across builds.

Setup: 11 interleaved rounds, wall time from the program's own `Instant`, on a 16-vCPU shared
Proxmox guest with load average about 6.8.

| Build | Median | Min | Max | vs `rustc -O` |
|---|---|---|---|---|
| Rattle dev | 583.1 ms | 535.8 | 610.6 | +4.8% |
| Rattle O3 | 542.8 ms | 521.6 | 593.0 | -2.4% |
| LLVM, `-march=x86-64-v3` | 570.2 ms | 540.3 | 804.8 | +2.5% |
| LLVM, baseline x86-64 | 581.5 ms | 525.5 | 608.5 | +4.5% |
| `rustc -O` | 556.2 ms | 531.0 | 698.1 | |

Rattle O3 and LLVM are both within F2's 10% of `rustc -O`. The queue is bound by contention, not
codegen: even Rattle dev is within 5%. So this gate does not discriminate between back ends, and
the CPU-bound `bench/collatz.rs` is reported beside it:

| Build | `collatz.rs` median |
|---|---|
| Rattle dev | 692.4 ms |
| Rattle O3 | 631.2 ms |
| LLVM, `-march=x86-64-v3` | 628.0 ms |
| LLVM, baseline x86-64 | 618.2 ms |
| `rustc -O` | 417.2 ms |
| `rustc -O -C overflow-checks=on` | 612.5 ms |

Binary sizes: LLVM 76 KB, Rattle O3 185 KB, rustc 4.5 MB (std linked statically, unstripped).

## Asked by the Danger front end

What the prototype's native output (`danger build --backend llvm`) needed from `tools/mir-llvm`,
and how the front end works around each until the tool has it:

- **128-bit division and remainder.** `udiv` and `urem` on `i128` become calls to compiler-rt's
  `__udivti3` and `__umodti3`, and the freestanding link has no compiler-rt, so `ld.lld` fails with
  an undefined symbol. `clang-19 -O3` emits `__udivti3`, `__umodti3`, `__divti3` and `__modti3`
  for `i128` division and remainder on both targets. The ask: link clang's builtins
  archive (`libclang_rt.builtins-<arch>.a`) or add them to `runtime.c`, for both targets, plus a
  differential program that divides `u128`s. The workaround: `danger-rt`'s `choose_range`
  computes its modulo in 64 bits.

## What is trusted

The table in syntax-v3 ("What is trusted") gains these rows for the LLVM path. None of them is
proved.

| Component | Size | Why it is trusted |
|---|---|---|
| `mir-llvm` (decoder, layout port, emitter) | ~4,900 lines of Rust | translation from MIR to LLVM IR; checked only by differential tests |
| LLVM 19 (`opt`, `llc` via clang) | | optimizer and code generator |
| `ld.lld` | | linker |
| `runtime.c` | ~290 lines of C | syscalls, threads, futex and TLS, outside `logic/semantics` |
| `qemu-aarch64` | | AArch64 evidence so far comes from emulation, not hardware |
| kernel syscall tables | | `system_calls.rs` is generated from the host's headers |

The layout port is the riskiest piece: a mismatch would corrupt data silently. The differential
tests exercise it through niche-tagged enums, `Option<&T>`, `Result` and `HashMap`. It should get
its own test, comparing `size_of` and tag placement for every type in std against
`compiler/backend/abi/layout`.

## Next

1. **Stack-overflow probes and thread guard pages.** This closes the one known divergence.
2. **The fence-as-swap question.** Pick either a library change or an emitter rule.
3. **The remaining vector operations,** `Label`/coroutines and `CFunctionPointer`, plus more
   differential programs. Start with Rattle's own `tests/programs` and the dialect tests, run in
   bulk.
4. **Port the tool into the fork as `compiler/llvm`, in Rattle,** behind a `rattle llvm` step,
   keeping this Rust version as the oracle until they agree.
5. **Danger `relaxed`:** once MIR has it, emit `monotonic` on x86-64 and `acquire` on AArch64,
   with the `llc` table above as a regression test.
6. **Lemma-gated attributes** (`nsw`, `inbounds`, `noalias`), each tied to a fault in
   `logic/semantics`.
7. **Real AArch64 hardware** for timing. qemu gives correctness, not speed.
