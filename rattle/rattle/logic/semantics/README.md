# MIR's semantics

MIR is the language that source is lowered to, proved in and compiled from. These libraries say what a MIR program does. In each, the definitions in `src/` are trusted, and AnTT checks `src/Proofs/` and `tests/`.

## Big ideas

- **A local is a value, and memory is bytes.** A layout converts between the two. Enums use niches, and each byte of a pointer carries its provenance. A stored value loads back, and a copy only loses information, though a `maybe_nan`'s NaN may change its bits.
- **Generic code isn't copied.** It takes types, constants and witnesses as arguments, and builds more from them. A witness is the impl that meets a bound, and a table is a witness at run time.
- **No constant is computed at run time.** An impl's constant is a read-only static, or is forwarded from one of its own parameters: a witness's constant, or a const argument. So reading one is a load.
- **The target is a parameter.** It gives a pointer's size and alignment, the largest alignment of an integer, the byte order, the widest atomic, which fetches are one instruction, and the page size, which a backend has to check at entry. It also says whether there are system calls, mapping, threads and thread locals. The [type checker](../guarantees/typecheck/README.md) refuses one that the target lacks, and using it faults. The exception is a panic's `report`, a system call that every target has. Nothing holds foreign code to that. A crate may list the targets that it supports. The default, and the only one so far, is `x86_64-linux`.
- **Arithmetic has a mode.** `strict` faults on integer overflow or a NaN, `wrapping` wraps an integer, `saturating` clamps one, and `any_nan` is float arithmetic that may give any NaN. The type `maybe_nan` has one NaN with no bits, so its arithmetic is total and deterministic. That NaN gets bits when it becomes bytes, or from `choose_bits`.
- **A function means a tree.** Its nodes are choices, operations and calls, and its leaves return or fault. A call is just a node, so a function's tree doesn't depend on any other body.
- **A fault is undefined behavior,** which a proof has to rule out. An ill-typed statement faults too. An abort is defined, and says why it happened.
- **MIR has no files or processes.** A platform describes each of its system calls: the memory that it touches, and what it may answer. A call is two steps, a request and a reply, each with an event in the trace. So calls can overlap, and a read can return what a write that is still under way has sent.
- **The machine picks addresses,** so a proof has to cover every placement. A pointer reaches only the allocation, or block, that it came from.
- **One machine interleaves the threads' trees.** Each thread has a view, which is the set of accesses that it has seen. An access that conflicts with an unseen one is a race.
- **Termination has a precondition on the run,** usually that it is fair: no thread stays runnable without moving, and no atomic write is passed over forever. A deadlock is a fair run that never ends.
- **Much is left to libraries.** MIR has no lifetimes, drops, closures, `Box`, allocator or `join`.

## Reading order

| Library | Depends on | Read | Then skim |
|---|---|---|---|
| `integers` | | | `Integer` |
| `ieee` | `integers` | `Float`, `Round` | `Arithmetic`, `Compare`, `Convert`, `Bits` |
| `language` | `ieee`, `integers` | `Syntax`, `Target`, `Types`, `Value`, `Floats`, `Bytes`, `Layout` and its parts, `MemoryOp` | `Operators`, `Bits`, `Options`, `Limits` |
| `trees` | | `Node`, `Tree` | `Tree/Encoding` |
| `denotation` | `language`, `trees` | `Operations`, `Constants`, `Tables`, `Denotation`, `Platform`, `Program` | `Context`, `Expressions`, `Intrinsics`, `Vectors`, `Sha256`, `Bulk`, `Coroutine` |
| `memory` | `language` | `Result`, `Memory` | `ThreadLocals` |
| `machine` | All of those | `History`, `World`, `Machine`, `Fairness` | `Statics`, `Thread` |

## Vectors

A vector has a type of its own, so a backend needn't guess which arrays belong in vector registers. It is aligned to its size, so unaligned code uses an `unaligned` place. Its lanes are scalars. A mask can be `bool` lanes, integers' top bits, a number's bits or a count, since processors have each. The number of lanes is part of its type, and can be a const parameter. `each_lane` runs a scalar operation in every lane, so vectors need almost no arithmetic of their own. A fault in any lane is a fault, even if a `select` then discards that lane. So such code uses `wrapping`, `any_nan` or `maybe_nan` lanes, or selects safe operands first.

A `simd` type whose count isn't a power of two, or whose lanes aren't scalars, has no layout.

The type checker takes an operation on vectors at any count, but only at a concrete lane type, unless it converts to or from an array. A backend splits a vector that is wider than its registers. We expect the operations to map as follows, but no backend targets these. SSE, AVX2 and NEON are closest to wasm's column.

| MIR | AVX-512, with BW and VBMI | wasm | SVE, at a fixed width |
|---|---|---|---|
| A vector of `bool`s | A mask register | A vector of all-ones and zero lanes | A predicate register |
| `select` | A blend | `bitselect` | `sel` |
| `shuffle`, `shuffle_by` | A two-source permute | A byte `shuffle`, or two `swizzle`s | Two `tbl`s |
| `swizzle` | A masked permute | `swizzle` | `tbl` |
| `to_bitmask` | `kmov` | `bitmask` | A short sequence |
| The SHA-256 steps | The SHA extension | Plain code | The SHA-2 extension |
| Gather and scatter | One instruction, for lanes of 32 bits or more | A branch for each lane | The same as AVX-512 |
| Masked load and store | One instruction | A branch for each lane | One instruction |

## Details and limits

- An integer's overflow or division by zero, and a cast that changes the number, are undefined. Wrapping and truncating have to be asked for.
- A NaN that comes out can be any NaN. Nothing is promised about its payload or quiet bit.
- A cast between a float and an integer takes only whole numbers other than -0, up to 2^24 for `f32` and 2^53 for `f64`. Other casts round, truncate or saturate.
- A float's `%`, `mul_add` and `to_whole`, and 128-bit division and float casts, aren't instructions on every processor, so a backend needs proved helpers for them. Some other operations need a test around their instruction, such as a wrapping `MIN / -1`.
- Of two zeros, a float's `min` and `max` give the first.
- `language/src/Layout/Rules.antt` chooses tags and niches. None is wider than 8 bytes, even in an enum whose fields are all aligned to 16.
- MIR never reorders fields: a type's `repr` gives their order. So foreign code may lay out the same type differently, as with a few enums that have several fields in a variant. Generic foreign types will be opaque.
- A type that's larger than the largest `isize`, or nested more than the build's `max_type_depth` deep, has no layout. Using one aborts at run time, but faults in a static, a thread local or a `dyn`'s size.
- There is no life before or after `main`. A thread local has no destructor, just as a static has none, and no hook runs when a thread or the program ends.
- A vector can have any power of two of lanes, and an alignment can be up to a quarter of the address space, which is 2^62 on a 64-bit target.
- A vector of `bool`s takes a byte for each lane in memory, and a backend picks its form in registers.
- A call's arguments and result must have the callee's own types, and Rattle's function pointers aren't C's.
- A `dyn`'s methods can be generic. Its table becomes a generic argument only inside a `with_witness`.
- `offset` wraps and never faults, and `distance` needs equal addresses or one block, but not a live one or its bounds.
- Sending uninitialized bytes to a system call is defined, so no fault rules out that leak.
- There is no aliasing model, so references are just pointers that aren't null.
- A cast from an integer picks its provenance at once: the exposed block that the address is inside, or none. So neither a function pointer nor a pointer past a block's end survives a round trip.
- Within one static, a function or a table has one address.
- An allocator's boxes share a block, so only a proof rules out going past the end of one, or using one after it's freed.
- A `fetch` that adds or subtracts is one step. Any other is a compare-exchange loop, unless the target has an instruction for it, and need never end while other threads keep changing the value. The loop can read older writes than one step can, so it may race where one step wouldn't.
- Every atomic acquires or releases, so there is no `Relaxed`, and the only fence is `SeqCst`.
- Atomics of different sizes on the same bytes race unless they are ordered.
- `SeqCst` accesses share one global view, so they can order accesses that would race under acquire and release alone. Mixed with release stores, tests show them to be weaker than C++20's.
- Only named operations can run out of stack or of room for witness tables: `reserve`, and allocating stack storage or a thread local. A function reserves its frame on entry, so a backend counts its helper routines' stack in the frame. Each may always abort. The compiler's theorem doesn't yet say when there is room.
- One operation, `reserve for_tables`, builds tables. It comes as a function starts, if that has a generic parameter or a term. It also comes as a `with_witness` starts, and at a `dyn`'s generic method. The machine keeps no cache, and the program's allocator has no part in it. A backend has to prebuild a static's tables. A `dyn` reaches only its own parts, so lowering has to list every supertrait among them. No theorem says that other code can't meet a full cache: a backend may count that as a stack overflow, on any entry or before `main`.
- Using a table never runs out of room. But a type that is too large or too deep has no layout, so a statement that needs one still aborts with `type_overflow`. So does one that needs a method or part that is too deep.
- There are five kinds of abort. A panic is `user_abort`, and the stack, the heap, types and tables have one each.

## What no source lowers to yet

The backends and the interpreter have these, but only their tests use them:

- On numbers: `is_nan`, `canonical`, `minimum`, `maximum`, `bit_nand`, `bit_deposit`, `bit_extract`, `three_way`, both carryless products, and both funnel shifts.
- On vectors: `lane_indices`, `get_lane`, `set_lane`, `shuffle_by`, `to_bools`, `reinterpret`, a `swizzle` in blocks, the masks `true_lanes` and `first_lanes`, the four masked or scattered accesses, and the SHA-256 steps. So the library moves lanes one at a time, except in `swizzle_dyn` and by literal indices.
- On memory: `prefetch`, `offset`, `distance`, `fence`, and a bitwise `fetch`. The library's fence is a swap, and its bitwise updates are loops.

## Not modeled

- Const arguments wider than a word, and a yield inside a `with_witness`.
- `f16`, `f128`, other rounding modes and exception flags. We assume that the processor rounds to nearest, keeps subnormals, masks traps and is in no alternate mode, at entry and after every foreign call. That rules out x87.
- Functions such as `sin` are left to libraries.
- `alloca`, generic statics, and C function pointers in statics.
- Constants and tags that depend on the target, such as a negative `isize`, a field's offset or `repr(usize)`. Code that has one is lowered once for each target.
- `repr(packed)`, `repr(u128)`, a niche in `NonZeroU128`, a valid range that wraps, unions, and the `repr(C)` layout of an enum with fields.
- A `with_witness` that knows a `dyn`'s fixed parts, such as `Item = u8`, or which trait each part of a `dyn` of several is for, and a check that no label is inside a scope.
- Volatile accesses, a weak compare-exchange, compiler fences, and hints for an optimizer such as `assume`.
- Load-linked and store-conditional loops, so aarch64 will need its LSE instructions, and RISC-V its Zabha and Zacas extensions.
- A bitwise `fetch` that is one step on every target, so that it can't starve.
- Vectors of three lanes or another count that isn't a power of two, unaligned gathers and masked accesses, negative `swizzle` indices, and a mask whose lanes must be all ones or zero.
- Vectors whose width is known only at run time.
- Relaxed vector operations, whose results may vary between processors, such as a float sum in any order.
- Growing a mapping so that its pointers stay valid, reserving pages without committing them, and guard pages. An unmap never fails, so a backend ignores Linux's refusal.
- Building an enum in place.
- Ending a variable's storage before its scope does.
- A fault at once when foreign code frees its caller's storage. It comes when that scope ends.
- A program's arguments and environment. A platform adds them as statics.
- Stack bounds. Removing the guards will need a size on each reservation, a count of each thread's free stack for preconditions to name, and an unchecked mode in which overflow is undefined. Those sizes must allow for inlining, which moves a callee's frame into its caller's.
- Signal handlers and shared mappings.
- Progress in a program that never ends. Neither `Terminates` nor `Deadlocked` sees one stuck thread while others run.
- 32-bit x86, where a `u64` is aligned to 4 and a `u128` to 16.
- Device memory and interrupts. A target without threads is one core with interrupts off, so a proof there says nothing of races. Without system calls, a run shows only how it ends, and a panic's text.
- Which system calls can block, and which of their operands a backend passes on. A thread in one is never deadlocked.
- A system call that may either fail or stop the program, such as `execve`. A call always exits or never does.
- That foreign code never performs `await_reply` itself, which would forge a reply.
- That a system call's `footprint` doesn't depend on a pointer's provenance. A compiler that copies bytes as they are needs that of its platform, and needs foreign code not to look at padding. No theorem says yet that memory holds only numbers below 256, which one law assumes.

A system call has a name, such as `"read"`, and only a backend knows its number. A name alone doesn't make a call portable: flags, struct layouts and the order of operands differ too, and aarch64 lacks some calls, such as `open`. A backend refuses a name that its target lacks, and its theorem has to cover its table of numbers.

Mapping pages, spawning and futexes are built in. A remap may be refused for no reason, which leaves no event. A spawn names its thread's stack size, or 0 for the default. MIR only records it in a refusal. A compiled thread may take that much memory, and some for its runtime. `machine/tests/src/Linux.antt` is a toy platform with five calls. No platform can describe `/proc/self/mem`. A call's buffers have to follow from its operands and at most two loads, which allows `sendmsg` but not `sendmmsg`.
