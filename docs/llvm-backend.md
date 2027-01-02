# The LLVM backend

Danger has two backends over one MIR. Rattle's own backend (dev and O3) is for the edit loop.
LLVM is for the speed of pure Rust and for AArch64. This note says how MIR maps to LLVM IR, what
the first working version does, what it measured, and what still needs the proof track.

Compiler paths are relative to [`rattle/rattle/`](../rattle/rattle/).
Paths beginning with `docs/`, `proofs/`, `examples/`, `crates/` or `bench/`
are relative to the repository root.

## Where it lives and why

The backend is a separate Rust tool, `tools/mir-llvm`. It reads the `.rtm` files that
`rattle mir` writes and prints an LLVM module. `compile.sh` runs it, then `clang-19` and `lld`.

It is not yet Rattle code in `compiler/llvm`, for three reasons:

- A change to the tool rebuilds in seconds. A change to the compiler is a 17-minute bootstrap.
- `compiler/backend` stays byte-identical to upstream, and the build host's shared checkout is
  never touched.
- The tool reads MIR through the same serialized form that `rattle interpret` reads
  (`compiler/cli/src/mir_file.rt`). So it sees exactly what Rattle's backends see, with no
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
clang-19 -O3 -march=x86-64-v3|armv8-a -moutline-atomics -c prog.ll; clang-19 -O2 -ffreestanding runtime.c
ld.lld -static -nostdlib  ->  executable
```

The whole program, std included, is compiled from MIR every time. On the queue benchmark that is
880 functions and 57,047 lines of IR. Emission takes 84 ms and `clang -O3` takes 1.07 s.

A proved build compiles the MIR that the verdict proved, and nothing else:

```
rattle verdict --mir ... --output prog.mir    (the whole program, its checksum in its last 8 bytes)
sha256sum prog.mir                            (recorded when the verdict passes)
compile.sh --verified prog.mir --sha256 HEX [--references X.rtm.references]... --output EXECUTABLE
```

`mir-llvm emit --verified` checks the SHA-256 before it decodes anything, then the checksum the
verdict wrote at the file's end. The verdict step has no types, and MIR erases references to
`NonNull`, so the alias facts cannot be derived from the proved units; they come from the `.references` files
that `rattle mir` writes for the program and `tools/mir-llvm/library.sh` for the library. A fact
is used only where its header matches the verified MIR on every parameter, so a stale file costs
speed, never meaning. On `alias_kernel` and `mpmc_handwritten`, the verdict's build has 267 and 306
`noalias` attributes, against 268 and 306 from the sources (95 and 77 without the files), the same
output, and run times within noise of the sources' builds, with or without the files (measured).

The driver passes available program and library `.features` files to the verified
emitter using `--features`. Set `DANGER_VERDICT_HINTS=1` to also pass `.inline`
files with `--hints`. In an 11-round run on an i9-14900K, enabling the inline
hints and trap weights together slowed `alias_kernel` from 254 to 329 ms.
These files are compiler inputs outside the verified MIR digest. A conditional ending in a direct abort
or unreachable statement on just one arm gets a cold branch weight on that arm.
Both successors remain in the IR.

## Types and layout

Layout is not LLVM's. `layout.rs` ports Rattle's algorithm, so that every value has the same
bytes, size, alignment and niches as under Rattle's backend. Statics, tables and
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

- `noalias` on slice parameters (see "Calls and ABI"), which rests on Rust's aliasing rules rather
  than on MIR's semantics

A `match` reads the variant from the tag. When the variants' tags are consecutive, as in almost every
enum, the emitter subtracts the first tag and selects the untagged variant for a tag outside the run.
That gives what comparing the tag with each variant's in turn gives, for every tag, so it claims
nothing new about invalid ones. LLVM kept the comparisons before the jump table of a `match`, which
made regex-automata's PikeVM about 1.45 times as slow as under rustc. Two tags, or tags with
gaps, are still compared one by one.

## ARM vector operations

The [NEON table](../rattle/rattle/library/core/src/arch/README.md#aarch64)
lists the AArch64 intrinsics the compiler lowers directly. The portable
bodies and LLVM lowering of `vbslq_u32` select each bit independently.
`vaddlv_u8` widens before it sums. In [NeonMasks.antt](../proofs/src/NeonMasks.antt),
`select_bit` checks the mask identity, `sum_fits` bounds the widened sum and
`minimum_zero_sign` checks the sign of a minimum of two zeros.
The [differential program](../rattle/rattle/tests/dialect/neon/src/main.rs)
checks mixed masks, unsigned comparisons across the sign bit, lane order
and both directions of the 32-bit and 64-bit reinterpretation. It also
checks the floating-point operations with mixed signs, NaNs and a store
that must leave its neighboring lanes alone.

## Fixed-size array loops

`IntoIter<T, N>` owns a window in an array. Its
[invariant and iterator contract](../rattle/rattle/library/core/src/array/iter.rt)
bound the remaining length by `N`. For `N = 2`, the AnTT lemma
[`pair_visits`](../proofs/src/ArrayPairs.antt) proves that at most two
guarded visits preserve the final state and the unvisited suffix. The state
can record side effects, and the suffix matters for values with destructors.
The lemma covers early termination and an initially empty or partially
consumed window.

The emitter looks for the inlineable array constructor, the move into
iterator storage and the matching `next` and discriminant switch in the loop
header. Both methods must resolve to the core array implementation with
the constant length two. Each back edge gets the same
`llvm.loop.unroll.full` hint. LLVM still establishes whether unrolling is
legal. The emitter leaves the exit checks and cleanup paths in place.
Skipping this hint for existing iterators avoids missed-transformation
warnings for dynamic start indices. Builds without inline hints, including
`--verified`, retain the original loop.

The [differential program](../rattle/rattle/tools/mir-llvm/tests/programs/array_pairs.rs)
checks a fresh pair, partial consumption, early return, `continue` and a
larger array. Its output matched rustc, the interpreter, both Rattle builds
and LLVM on x86-64 and AArch64. The proof concerns the iterator model.
Generated code and timings are checked separately.

## Appending fixed-size slices

The standard library gives [`Vec::extend_from_slice`](../rattle/rattle/library/alloc/src/vec/editing.rt)
an `#[inline]` hint. Inlining exposes a caller's constant slice length to
the bulk copy. Capacity checks, allocation and the element-wise `Clone`
path keep their existing contracts. There is no new lowering rule.

In the [differential program](../rattle/rattle/tools/mir-llvm/tests/programs/vec_extend.rs),
`append_words` appends each `u64` as eight little-endian bytes. On x86-64
and AArch64, LLVM 19 generated direct stores with calls only for growth
and allocation failure. The program also exercises dynamic and empty
slices and checks that cloned strings are independent.

The backend translates the hint to `inlinehint`. On the gzippy port,
`--no-inline-hints` produced byte-identical input IR before and after
the annotation. With hints enabled, the writer's fixed-size append became
an `i64` store. These code generation checks depend on LLVM's inliner.

## Narrow integer offsets

In a loop such as `a[base + i] = (base + i) as u16`, LLVM 19 can use the
same 64-bit lane for the address and the value being stored. This requires
packing wide values down to 16-bit elements on each iteration. The emitter
gives LLVM a separate narrow addition for the value. It retains the full
addition, all bounds checks and the original array address.

The rule matches a wrapping integer addition by a constant followed
immediately by a truncating cast, allowing one intervening copy of the
sum. Checked and saturating operations keep their normal lowering.
[NarrowOffset.antt](../proofs/src/NarrowOffset.antt) proves the low bits
agree for all source and destination widths, including a carry out of
the source word. Signed integers have the same low-bit operation. The
[differential test](../rattle/rattle/tools/mir-llvm/tests/programs/narrow_offset.rs)
covers a partially filled array, both operand orders, signed values and
release overflow.

## Pointer updates in a chain walk

In gzippy's single-worker compressor a link is a signed 16-bit byte
offset. The candidate pointer starts at `base + old`. After reading the
next link, the loop updates the pointer by `next - old`. Recomputing
`base + next` would remove the subtraction and the dependency on the
previous pointer.

[PointerDelta.antt](../proofs/src/PointerDelta.antt) checks the arithmetic.
`delta_fits` bounds the difference of the widened links to ±65,535.
`step` preserves the address relation and `same_probes` extends it to
every position in a finite chain. This assumes a fixed live allocation,
valid probes and an index width that can represent the difference.
The proof concerns byte indices. A compiler pass would also need to
establish those preconditions and preserve provenance.

The [experiment](../bench/gzippy-2026-12-21/README.md#pointer-experiment)
saved 3.08 billion instructions but won only five of eight rounds.
Danger still emits the original pointer update.

## Calls and ABI

Inside the program, the LLVM backend uses its own calling convention. Rattle's native ABI uses
reserved registers: r14 holds the thread-local offset and r15 the stack limit (see
`compiler/backend/x86`). It only has to be consistent within one backend, because a program is
compiled whole by exactly one backend, std included. So the LLVM path does not reproduce it.

- **Scalars** are passed and returned by value.
- **Slices** (`core::slice::RefSlice<T>` and `MutSlice<T>`) are passed as rustc passes them: the
  start as a `ptr`, then the length as an `i64`.
- **Other aggregates** are passed by pointer to a caller-owned copy and returned through an `sret`
  pointer.
- **Unit and zero-sized values** are dropped from signatures.

Every function is `nounwind` under the default `--panic abort` (matching rustc with `panic=abort`). Under `--panic unwind`, `mir-llvm` emits `invoke`/landing-pad unwind tables with `libunwind`, matching Rattle's native `--panic unwind` support ([unwinding.md](unwinding.md)).

#### Reference conversions

A reference made from a raw pointer inherits the lower bound 1 from
[the pointer layout](../rattle/rattle/logic/semantics/language/src/Layout/Scalars.antt).
On these targets a null pointer has address zero. For defined addresses,
[NonNull.antt](../proofs/src/NonNull.antt) checks both directions of the
equivalence on the conversions actually reached in a trace. This justifies
the non-null condition alone. The proof says nothing about the value
stored at an address or which threads may change it.

For a reborrow of a `NonNull` local or its fields, the emitter compares
the resulting pointer to null with `icmp ne ptr` and passes the result to
`llvm.assume`. The comparison folds away when LLVM already knows the
address is nonzero. A local bound by an enclosing `WithStorage` already
names a distinct stack slot and keeps the `nonnull` operand bundle. Raw
pointer conversions, indexing and transmutes also keep it. Both forms
state the condition in `NonNull.same_traces` at exactly the conversion.
[The differential test](../rattle/rattle/tools/mir-llvm/tests/programs/static_reference.rs)
reads two internal atomics through the same helper. One stays at −1. The
other must yield 42 after joining its writer.

LLVM 19 retained redundant bundles on the owner of a boxed table through
inlining. Using the comparison on reborrows let it infer `nocapture readonly`
on that parameter in gzippy's lazy parser, reducing 19 loads of the table
pointer to one. The inserts still write through that pointer. On x86-64,
single-worker Silesia compression at level 6 went from 22.27 to 21.58
billion retired user instructions with byte-identical output.

The stack exception matters on a different path. At eight workers,
decoding a 514 MB Parquet gzip file ran 40.54 billion user instructions
when stack reborrows also used comparisons, up from 37.95 billion. The
single-worker run did not show the increase. Preserving the stack bundles
restored the previous instructions in the hot decoder after accounting for
relocations, and the eight-worker run retired 37.96 billion instructions.

**`noalias`, following Rust's rules.** Reference parameters get the attributes rustc gives them:

| Parameter | Attributes |
|---|---|
| `&mut [T]` (its start pointer) | `noalias nonnull noundef align(T)` |
| `&[T]`, where `T` holds no `UnsafeCell` outside its pointers (Rust's `Freeze`) | `noalias readonly nonnull noundef align(T)` |
| `&[T]` otherwise | `nonnull noundef align(T)` |
| `&mut T`, `T` sized | `noalias nonnull noundef align(T) dereferenceable(size of T)` |
| `&T`, `T` sized and `Freeze` | `noalias readonly nonnull noundef align(T) dereferenceable(size of T)` |
| `&T` otherwise, such as `&AtomicU64` | `nonnull noundef align(T) dereferenceable(size of T)` |

`dereferenceable` is left off when `T` has size 0.

The emitter decides `Freeze` per monomorphized instance, by walking the concrete type for
`core::cell::UnsafeCell`, through which Rattle's `Cell`, `RefCell` and atomics all go.
`mir-llvm emit --no-alias-attributes` (and `compile.sh --no-alias-attributes`) leaves them off,
for measurement.

**The price:** `unsafe` code must obey Rust's aliasing rules (Tree Borrows). Code that writes
through a `&T` or `&[T]`, or reaches what a `&mut` points to through another pointer during the
call, is undefined behavior on this path. MIR's semantics does not forbid it, and neither the interpreter,
the checker nor Rattle's backend detects it. Rattle's standard library was written against
Rattle's model, not Tree Borrows. So its `unsafe` code is checked for this only by the
differential tests. **Open item for the proof track:** state Tree Borrows' rule for function
arguments as a MIR-level obligation on `unsafe` code, and prove the library meets it, or find
where it does not.

**How thin references reach the emitter.** MIR erases `&T` and `&mut T` to `NonNull`
(`compiler/lower/src/erasure/forms.rt`). A new field in `mir::Function` would change the struct
literals in `compiler/backend`'s own tests, which must stay byte-identical, so the kind travels
beside the MIR instead. `rattle mir --output X.rtm` also writes `X.rtm.references`, in the MIR
file format. It holds one header for each of the crate's own functions with a `&` or `&mut`
parameter (`Session::reference_headers` in `compiler/driver/src/references.rt`):

- The header is the function's own signature erasure (`lower`'s `reference_header`). Each
  pointee is erased after the signature's terms, so the MIR's term numbering is unchanged, and
  the MIR itself is byte-identical to a build without the file.
- Its `variables` are the parameters' pointees, and its name has one letter for each parameter:
  `s` for `&T`, `u` for `&mut T`, `-` for any other.
- `mir-llvm` reads `X.rtm.references` when it is there (`Program::references`) and, per
  monomorphized instance, attaches the attributes only if the header's generic count and
  parameter count match the MIR's and every header parameter resolves to the same concrete type
  as the MIR's. Anything else leaves that function's parameters bare.

Closures, coroutines, drop glue and other functions with no source signature get no thin-reference
attributes. They stay correct, and may be slower than rustc's. The header's pointee terms are not
covered by the erasure's proofs: `add_type` asks for `GetsTerm` on the pointee, which the
signature's specs do not give. That is an open item for the proof track.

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

`dyn` calls go through tables. A table global is `{size, align, slots...}`, one per concrete witness.
A call through a table becomes a call to a dispatcher. When the program creates at most four tables
that the call could meet, the dispatcher compares the table pointer with each and calls the matching
instance directly, so LLVM can inline it. With more, it loads the method from the table's slot, as
rustc does with a vtable. `size_of_val` on a `dyn` part works the same way (`@table.part.N.size`).
Before the slots, every query compared all the tables in turn, so a `dyn` call cost more the larger
the program. A table that has the right trait but no such method holds a function that stops the
program in that slot. [`tables.rs`](../rattle/rattle/tools/mir-llvm/src/emit/tables.rs) assigns the
slots: two queries share one when no table answers both. Dispatchers are computed to a fixpoint,
because a dispatched callee can create new tables.

Tables are compared by pointer. `IsSame` on two tables (as in `core::any` downcasts) is `icmp eq
ptr`, since there is one global per concrete witness. `TablePart` from a runtime table goes
through `@table.part.N.table`, which maps each table to its part's table.

`WithWitness` (opening a `dyn` value's table, as in upcasts and opened boxes) emits its body once
per table of that trait the program creates, and selects by table pointer, or past four tables by a
`switch` on the number in the table's slot. Another table can
appear after a function that opens one has been emitted. Such functions are re-emitted until the
set of tables stops growing.

**Open questions for the proof track:**

1. Closed-world dispatch, table identity by pointer and `WithWitness` by enumeration are sound
   only if every table a program can reach is created by code the emitter saw. That holds for a whole-program static link with no dynamic loading. It needs
   stating as a theorem before plugins or `dlopen` exist.
2. Polymorphic recursion would make the monomorphizer loop. Rattle's own backend must already
   rule it out somewhere. Find where, and make the LLVM path rely on the same check rather than a
   depth limit.

## Shards

A program that links foreign code and has more than 5 MB of MIR is compiled as 64 LLVM modules in
parallel, each cached by its content (`shard.rs`). LLVM inlines only within a module, so what goes
where decides the speed of the program:

- A function that only one other function refers to goes to that function's shard, unless the group
  grows too large. The others go by a hash of their names, which keeps most shards cached after an edit.
- A function that only its own shard refers to stays `internal`. The rest are `hidden`.
- By default the shards are ThinLTO modules, and the linker inlines across them.
- With `DANGER_NO_LTO=1` each shard is compiled to machine code on its own. It gets an
  `available_externally` copy of each small function that it calls (up to 120 lines of IR, or 600
  with an inline hint) and of each small constant that it reads.

[`tests/sharded.sh`](../rattle/rattle/tools/mir-llvm/tests/sharded.sh) checks that a program prints
the same in one module, in shards with copies and with ThinLTO.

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

Strict `add`, `sub` and `mul` are emitted with no `nuw` or `nsw`. Operators.antt
(`logic/semantics/language/src/Operators.antt`) does make a strict overflow undefined, but that
alone does not justify the flags: nothing proves that an LLVM poison value can arise only where
the MIR run faults, and a review found no check in the same function dominating most of the
operations that carried them. With every flag removed, no benchmark ran measurably slower. In
`bench/collatz.rs` the flags had made no difference either. A flag may come back on an operation
that a check in the same function dominates, once the translation lemma below is proved.
Division and remainder become plain `sdiv`, `udiv`, `srem` and `urem`, whose zero-divisor UB
matches MIR's fault, and the dialect's check comes first. Saturating and truncating casts are
emitted explicitly. `Abs(Saturating)` clamps `MIN` to `MAX`, and `Abs` of an unsigned value is
the value itself.

`BlackBox` is an empty `asm` that takes the value in a register, with a memory clobber. A value
wider than 64 bits does not fit one register, so it goes through a stack slot whose address the
`asm` takes. A single `"=r,0"` operand on AArch64 had kept only the low half of an `i128`.

**Open lemmas for the proof track** (each one would justify an attribute the emitter could add):

1. *Poison is a fault:* if a MIR program has no fault, then no `Strict` add, sub or mul in it
   overflows, so `nuw`/`nsw` on an operation that a check dominates never makes a poison value
   that a faultless MIR run would not have. Until this is a theorem about the translation, no
   flag is emitted.
2. *Not done, candidate:* strict casts that would change the number are faults too, so `trunc nuw`
   and `trunc nsw` would be justified on the same grounds.
3. *Not done:* `llvm.assume` from range facts. No lemma yet gives a range LLVM cannot already see.
4. *The Rust dialect's checked operator panics only on overflow:* a Rust-dialect `a + b` in core,
   under the contract `panics_only_if { 2 ^ 8 ≤ a + b }`, left the goal unproved at 255 + 1,
   where the prover found an `abort heap_overflow` reachable through the panic path. With this
   lemma, integer `sum` and `product` can combine through Rust-dialect helpers and wrap in a
   release library, as rustc's do.
5. *Pointer steps in bounds:* rustc emits `getelementptr inbounds` for field and index
   projections and for `ptr::add`. In `bench/generic_dispatch.rs` the static loops use
   `iter_mut()`, whose `next` calls `core::slice::patterns::split_first_mut`. That function makes
   the rest of the slice with the MIR intrinsic `WithAddr(first, Add(Strict, Addr(first),
   SizeOf(T)))`, which `mir-llvm` lowers as `ptrtoint`, `sub` and `getelementptr i8` without
   `inbounds`, since `WithAddr` may move a pointer anywhere. The loop's exit tests the
   `Option<&mut T>` niche, `icmp eq ptr %rest_start, null`, which LLVM cannot fold, so the trip
   count stays unknown and nothing vectorizes. Marking just the `WithAddr` step of the four
   `split_first_mut` instances `inbounds` removes those four null exits, the static loops
   vectorize (154 `<4 x i64>` operations in `main`, from none), and the output is unchanged.
   No new library function is needed. Each call's dominating check, `IterMut::next`'s
   `len == 0`, discharges `split_first_mut`'s `requires { 1 ≤ length slice.old }`. The lemma
   for the proof track: in a proved program, whenever `split_first_mut`'s precondition and the
   `MutSlice` validity of its argument hold (`start` points to `len` elements of `T` in one live
   allocation), `addr(first) + size_of::<T>()` lies in `first`'s allocation or one past its end.
   So `getelementptr inbounds i8, ptr first, i64 size_of::<T>()` gives the same pointer as
   `WithAddr`, with the same provenance. And since no live allocation contains address 0, it is
   non-null. With that lemma, `mir-llvm` marks that one step `inbounds` by the function's path, as
   it recognizes `relaxed_*`. `split_last_mut` and any other `with_addr` step in core need the
   same lemma for their own preconditions. MIR's `Offset` wraps (`core::ptr`'s `offset` is
   `with_addr(wrapping_add(..))`), so `inbounds` on every `Offset` or `WithAddr` would add UB.
   Place projections (field or index, as `slice::Iter::next`'s `&items[index]`) need the second
   lemma: for every projection evaluated in a proved program, the address stays within the
   base's allocation or one past its end.
**Release builds wrap, as Rust's do.** In a crate built with `--no-debug-assertions`, which
`danger build --release` passes, the fork's elaborator
(`compiler/elaborate/src/emit/arithmetic.rt`) emits the Rust dialect's checked `+`, `-` and `*`
as the wrapping intrinsics. It takes `<<` and `>>` amounts modulo the width, and keeps the checks
on `/`, `%` and indices, as rustc does. A 128-bit shift amount keeps its low 64 bits before the
width's mask, so `1u32 << ((1u128 << 64) + 5)` is 32, as under rustc; a checked shift still
saturates it, so it stays out of range and panics. The standard library is built in the same mode
as the program (`tools/mir-llvm/library.sh`, cached per mode). The mode reaches only Rust-dialect
code, so integer `sum` and `product` step through Rust-dialect helpers in
`library/core/src/iter/accumulate.rt`, whose `+` and `*` wrap in release as rustc's do
(`#[rustc_inherit_overflow_checks]`). Their contract is the total wrapped to the type's width,
which holds in both modes. A 128-bit `*` wraps in place as the low half of `overflowing_mul`, as
the narrower ones do, so 128-bit `+`, `-` and `*` all wrap; `scripts/release-wrap.sh` checks that Rattle
O3 and LLVM print what `rustc -O` prints. The LLVM path and Rattle O3 compile that same MIR. Before
this, every build kept the checks. In `bench/collatz.rs` LLVM's optimizer removed none of the
four checks in the hot loop, and checked collatz ran 1.52 times as long as under `rustc -O`.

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

The runtime prints only that stack or memory ran out. Panic text comes from the library through `report`. Exit statuses
match Rattle's:

| Abort | Rattle | LLVM, x86-64 | LLVM, AArch64 | Status |
|---|---|---|---|---|
| `UserAbort` | `ud2` | `ud2` | `udf #0` | SIGILL, 132 |
| stack, heap, type or table overflow | `int3; ud2` | `int3; ud2` | `brk #0` | SIGTRAP, 133 |

`tests/programs/overflow.rs` panics with the same message and status 132 under all five
runners.

**A program that links native libraries ends as `rustc -C panic=abort` ends it:** `UserAbort` is libc's
`abort`, SIGABRT and status 134, in `runtime/hosted.c`. Its messages differ from rustc's in four ways.
They leave out `thread 'NAME' (ID)` and the note about `RUST_BACKTRACE`. A bad index or range is named
without its numbers. A failed print names `library/std/src/fmt/printing.rt`, as rustc names its own
library's file. A path in the package starts with `units/CRATE/`. `scripts/test-hosted-panics.py`
compares each case with Cargo's build of the same program.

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

**Every `SeqCst` operation is `volatile`.** A user's `SeqCst` store to a local `AtomicU64`,
followed by a `SeqCst` load, is also a fence in Rattle's model, and LLVM deleted the store
(`tests/programs/seq_cst_local_fence.rs`). So the emitter marks every `SeqCst` load, store, RMW
and compare-exchange `volatile`. LLVM may then neither delete, merge nor forward one, and the
instructions are the same as before: `xchg` and `lock` forms on x86-64, `stlr`, `ldar` and `al`
RMWs on AArch64. Adding a fence after every `SeqCst` operation was rejected, as it costs an
`mfence` or `dmb` on each one.

**Proof obligation for the proof track:** that the targets' mappings implement `after_seq_cst`
and `before_seq_cst` for an operation on any address, so that keeping each instruction is enough.
The argument: on x86-64 a `SeqCst` store or RMW is a locked instruction, which drains the store
buffer, and a `SeqCst` load needs nothing more under TSO. On AArch64 an earlier store is ordered
before a `stlr` or an `al` RMW's write, and an `ldar` or an `al` RMW's read is ordered after any
earlier `stlr` and before every later access. The obligation is to prove that against the targets'
memory models, and to prove that `volatile` stops LLVM from reordering the operations in any way
the C++ model forbids for `seq_cst`. The `fence` rule above stays as it is.

### Waiting on an armed channel

The standard library's [MPSC signal](../rattle/rattle/library/std/src/lang/rust/sync/mpsc/signal.rt)
reserves the low bit of a counter to register one waiter. A timeout can leave
the bit set. On another wait for the same generation, the acquire load sees
the registration and the waiter can go straight to the futex. First waits
still spin briefly before trying to set the bit.

[ArmedWait.antt](../proofs/src/ArmedWait.antt) checks the two possible orders
of the sender's exchange and the futex comparison. A send before the
comparison clears the bit, so the expected word cannot match. A send after
a successful comparison sees the bit and owes a wake. The argument assumes
a single waiter and an atomic futex comparison and enqueue. The
[differential test](../rattle/rattle/tools/mir-llvm/tests/programs/mpsc_rearm.rs)
exercises repeated timeouts, delivery and disconnect.

## Debug information

MIR carries no spans. `compiler/mir/src/body.rt` has no location field, and the `.rtm` format
has none. Panic locations survive because elaboration bakes `file:line:col` into the panic
message as data. So the LLVM build prints the same location as Rattle's.

DWARF line tables would need MIR to carry spans. That is a MIR change, which affects both back
ends and the interpreter's checksum, so the spike emits no debug info.

## Differential tests

`cargo test --release -p dangerc --test optimizer -- --ignored` compares what Danger's own optimizer
writes for a `.dg` file: random counting loops against answers worked out by the test, and one program
for each other short form. It builds each with rustc, Rattle, Rattle O3 and LLVM, for x86-64 and
AArch64. `BACKENDS` and `TARGETS` limit it. The `backends` workflow runs it each day on new seeds.

`tools/mir-llvm/differential.sh` runs each program in `tools/mir-llvm/tests/programs/` through:

- Rattle dev
- Rattle O3
- the MIR interpreter
- LLVM on x86-64
- LLVM on AArch64 under `qemu-aarch64`
- LLVM on x86-64 with `--no-alias-attributes`, an oracle: a program that differs only with the
  attributes on points at an aliasing fault, in the emitter or in unsafe code

It does this twice, in a debug lane and a release lane. The release lane builds the program and
the whole standard library without debug assertions (`library.sh`, cached per mode), as
`danger build --release` does. Each run's exit status, stdout and stderr, panic text included,
are compared against Rattle dev in the same lane. An LLVM build that fails is a failure, even
when Rattle's build fails too. An interpreter that runs out of steps or time counts as skipped.

**qemu cannot test memory ordering.** `qemu-aarch64` runs a guest's threads with the host's
x86-64 ordering, which is stronger than AArch64's, so a missing `dmb` or a plain `ldr` in place
of an `ldar` passes under it. The AArch64 lane checks values and control flow only. qemu also
drops the order between an `stlr` and a later `ldar` of another address, which AArch64 keeps. Ordering on
AArch64 rests on the mapping table under "Atomics" and on `scripts/arm-hardware.sh`, which `backends.yml` runs
daily on an ARM machine: `tests/litmus/ordering.rs` fails there if a forbidden outcome shows, or if its
controls, which race plain accesses, show none.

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
| `seq_cst_local_fence.rs` | a `SeqCst` store to a local `AtomicU64`, used as a fence between a store and a load |
| `black_box_wide.rs` | `black_box` of `u128` and `i128` values |
| `wide_shift_and_sum.rs` | a 128-bit shift amount, and `sum` of `i32`s that overflows (panics in debug, wraps in release) |
| `overflow_relations.rs` | comparisons that `nsw`/`nuw` would fold, such as `x + 1 > x` at `MAX` |
| `number_edges.rs`, `library_edges.rs` | integer and float edges, casts, ranges, `step_by`, parsing |
| `nan_bits.rs` | that each NaN-producing operation gives a NaN; its payload and sign are unspecified, and differ even between Rattle's own backends |
| `arguments.rs` | `std::env::args()` |
| `any_type_id.rs` | `Any` with `usize` and `u64` |
| `option_bool_array.rs` | the size of `Option<[bool; 4]>` |
| `atomic_bool_nand.rs` | `AtomicBool::fetch_nand`, which must store 0 or 1 |
| `saturating_abs.rs` | `saturating_abs` at `MIN` on every width |
| `vector_loop.rs` (fork `wip/llvm-simd`) | `std::simd` loops against scalar ones: wrapping arithmetic, shifts, `simd_min`/`simd_max`, `f32` lanes, `swizzle_dyn`, `to_bitmask`, casts, saturation |
| `crc32_pclmul.rs` (fork `wip/llvm-simd`) | crc32fast's `pclmulqdq` folding with detection, by the instruction and by the bodies, against a table CRC-32 |
| `memchr_sse2.rs` (fork `wip/llvm-simd`) | `memchr2` by SSE2 and by an `avx2` function, against `iter().position` |
| `many_threads.rs` | 10,000 threads with 16 GiB stacks, spawned and joined in turn; leaked stacks would fill the address space |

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
- **Vector operations** (fork `wip/llvm-simd`) are one LLVM vector operation each, by the table in
  [simd.md](simd.md) ("LLVM: what each operation lowers to"), when the lanes are integers of up to
  64 bits or floats and the count is a power of two up to 64. Lanes of `bool`s, pointers or
  `i128`, and other counts, still compile lane by lane.
- **`#[target_feature]`** (fork `wip/llvm-simd`): each crate's `MIR.features` gives a function
  LLVM's `target-features`, led by the `--target-feature` flags clang got, and its
  `#[inline(always)]` becomes `inlinehint`, as in rustc, so LLVM never inlines the instruction
  into a caller without the feature. A callee with a carry-less product, a swizzle or an
  intrinsic that needs a feature is compiled again with its caller's features, only for that
  caller, so an `#[inline]` body such as `u128::carryless_mul` reaches `pclmulqdq`.
- **`core::arch` intrinsics** (fork `wip/llvm-simd`) are matched by the `ItemId` of
  `core::arch::x86_64::NAME` or `extern-NAME`, never by name, and written as LLVM IR in place.
  One that needs an instruction is written in place only where the function's features have it;
  elsewhere the call goes to its MIR body, or, if it has none, to a helper with the needed
  features. `__cpuid_count` and `_xgetbv` are inline assembly.
- **Bit operations and the SHA-256 steps** are runtime functions written from the interpreter's
  definitions.
- **Float remainder** is `frem`, which on these targets calls the runtime's `fmod`/`fmodf`: exact,
  as Rust's `%` is.
- **Float `min` and `max`** follow the interpreter's NaN rule, `if x.is_nan() || y < x { y } else
  { x }`. The first version used LLVM's `minnum`, which differs when the first argument is not NaN
  and the second is.

**Not covered: calls through `extern "C" fn` pointers.** A `CFunctionPointer` compiles to the
Rattle function's own address, and an indirect C call uses the internal calling convention. That
is right only while both ends are Rattle code. No backend can run a program that calls one:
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
  to the container's performance cores, one thread per physical core, with `taskset`.
  `scripts/bench-quiet.sh` builds every benchmark, takes every lane of the build host so that no
  build runs, and starts each round only when no other thread has used more than 5% of a CPU on
  the performance cores over 5 s. Small jobs run on the efficiency cores (`light`), so the gate
  holds.
- 11 interleaved rounds, giving medians. Wall time is taken from the program's own `Instant`.
- Every build targets `x86-64-v3`: LLVM with `-march`, rustc with `-C target-cpu`, so both may
  use AVX2. `danger build --target-cpu NAME` passes the same choice to every backend.
- "Release" is what `danger build --release` builds: overflow wraps (`--no-debug-assertions` for
  Rattle, `-C overflow-checks=off` for rustc) and bounds checks stay.

| Benchmark | Rattle O3 release | LLVM release | LLVM release, no `noalias` | LLVM, checks on | `rustc -O` | `rustc -O`, checks on |
|---|---|---|---|---|---|---|
| `collatz.rs` | 418 ms | **375 ms** | 374 ms | 609 ms* | 400 ms | 776 ms* |
| `collatz_wrapping.rs` | 420 ms | **373 ms** | 374 ms | 373 ms | 400 ms | 400 ms |
| `sieve_matmul.rs` | 62.5 ms | **50.6 ms** | 51.6 ms | 51.0 ms | 51.8 ms | 55.0 ms |
| `alias_kernel.rs` | 542 ms | **307 ms** | 304 ms | 306 ms | 412 ms | 412 ms |
| `mpmc_handwritten.rs` | 535 ms† | 568 ms† | 543 ms† | 546 ms† | 569 ms† | 563 ms† |
| `word_frequency.rs` | **106 ms** | 129 ms | 200 ms | 130 ms | 160 ms | 158 ms |
| `generic_dispatch.rs` | 375 ms | 403 ms | 396 ms | 404 ms | **324 ms** | 324 ms |

Measured at fork commit 907d34a87, the compiler that `dev/fastloop.sh` builds from it, and the
standard library built in each mode by `tools/mir-llvm/library.sh`.

\* Checked collatz is sensitive to code placement: two builds with identical instructions, 16 bytes
apart, ran in 614 and 779 ms, and checked `rustc -O` has run in both 618 and 776 ms. Treat about
±25% on a tight loop as placement noise on this CPU.

† The queue is bound by contention, with runs from 491 to 701 ms, a spread of about a third in
every build. It does not discriminate between backends, so the `volatile` on its `SeqCst`
operations costs nothing measurable here.

`alias_kernel.rs` passes `&mut [u32]` and `&[u32]` slices, and thin references, to
`#[inline(never)]` kernels. They carry `noalias` in the IR, which is worth nothing measurable here:
without it LLVM still leads rustc by a quarter. `word_frequency.rs` is where `noalias` pays, 129
against 200 ms, through the hash map's `&mut self` methods.

`generic_dispatch.rs` is the one benchmark where `rustc -O` leads. Its static phase, generic
loops over `iter_mut()`, takes 288 ms under LLVM, 203 under Rattle O3 and 177 under rustc; LLVM
wins the dynamic phase, 114 against 147 and 171. rustc's `inbounds` on the iterator's pointer step
lets LLVM drop a null test and vectorize. Here that step is a `WithAddr` in `split_first_mut`, so
emitting `inbounds` there waits on its lemma ("Next"). Rattle O3 also beats LLVM on it and on
`word_frequency.rs`; why is not yet examined.

Two whole-program choices, measured the same quiet way against the LLVM release build (medians
of 11):

- **Full LTO stays off.** `opt -passes='lto-pre-link<O3>,lto<O3>'` and `llc -O3`, in place of
  `clang -O3`, ran `alias_kernel.rs` in 294 against 308 ms and `word_frequency.rs` in 128 against
  131, but `generic_dispatch.rs` in 416 against 405, and the rest level. Release speed is never
  traded between programs, so `compile.sh` keeps `clang -O3`. `mir-llvm` already emits one module
  with internal linkage, so the O3 pipeline sees the whole program either way.
- **`runtime.c` moves memory a word at a time.** `memcpy`, `memmove`, `memset`, `memcmp` and
  `bcmp` take eight bytes per step through unaligned `may_alias` loads, and `memcmp` orders the
  first differing word by byte-swapping it. `word_frequency.rs` ran in 124 against 131 ms, and no
  other benchmark changed beyond noise.

Compile times for collatz, measured once: `mir-llvm emit` 84 ms, `clang -O3` 1,071 ms, Rattle O3
127 ms, Rattle dev 22 ms, `rustc -O` 183 ms for collatz. Binary sizes: LLVM 76 KB, Rattle O3
185 KB, rustc 4.5 MB (std linked statically, unstripped).

## Asked by the Danger front end

What the prototype's native output (`danger build --backend llvm`) needed from `tools/mir-llvm`:

- **128-bit division, remainder and float conversion.** LLVM lowers these to compiler-rt calls
  (`__udivti3`, `__floattisf` and the rest). `tools/mir-llvm/runtime/compiler-rt/` vendors those
  builtins as source from LLVM 19.1.7, under their Apache-2.0 license, and `compile.sh` compiles
  them into every program, on both targets. `tests/programs/number_edges.rs` reaches each of them.
  `danger-rt`'s `choose_range` can drop its 64-bit workaround.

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
| `noalias`, `readonly` and `align` on reference and slice parameters | ~200 lines of Rust | correct only for programs that obey Rust's aliasing rules (Tree Borrows) |
| `nonnull noundef` on a returned reference (fork `wip/mir-llvm-speed`) | ~10 lines of Rust | holds in every run with no fault: a return value is checked against its type (`Denotation.antt`), and a `non_null` below 1 does not decode (`Layout/Scalars.antt`) |
| `nonnull` assumed where a raw pointer becomes a reference (fork `wip/mir-llvm-speed`) | ~15 lines of Rust | holds in every run with no fault: writing a local checks the value against the local's type (`Denotation.antt`), `retype` decodes at the new type (`Intrinsics.antt`), and a `non_null` below 1 does not decode (`Layout/Scalars.antt`). It states inside a function, where inlining keeps it, the fact a reference parameter's `nonnull` states at the call, so a slice iterator's `Option<&mut T>` loop has no null exit |
| core's `fence` as LLVM's `fence seq_cst` for `SeqCst`, nothing otherwise (fork `wip/mir-llvm-speed`) | ~30 lines of Rust | core makes a `SeqCst` fence a `SeqCst` swap on a fresh local, which the machine treats as a fence (`World.antt`), and leaves every other ordering empty, since every access already acquires and releases; `mfence` and `dmb ish` order every earlier access before every later one, as `Replay.antt` models a fence. That they implement the swap's `before_seq_cst` and `after_seq_cst` is open, with the rest of the `SeqCst` mapping (proof-track.md) |
| `inbounds` on a step the claim lists in `steps` (fork `wip/mir-llvm-speed`) | ~40 lines of Rust | only in a function whose MIR is exactly `WithAddr` of its two parameters: `keeps_steps` puts the pointer and the address in one live block. Waits on the compiler writing `steps` after the hints in the whole-program file, and LLVM 19's zero-offset rule is not yet checked with `opt-19` |
| Vector IR for `VectorOp` (fork `wip/llvm-simd`, `emit/lanes.rs`) | ~750 lines of Rust | each row of simd.md's LLVM table must mean what `Vectors.antt` says lane by lane; float `min`/`max` keep the scalar NaN rule and a float fold stays ordered. Checked by `ops_test.sh` and the programs |
| `core::arch` rows by `ItemId` (fork `wip/llvm-simd`, `emit/arch.rs`) | ~1,100 lines of Rust | each row's IR must do what the intrinsic's MIR body does; `arch_lanes.rs`, `crc32_pclmul.rs` and `memchr_sse2.rs` compare them. A row with needs runs only in a function whose features include them, from `MIR.features` and the CPU tables in `features.rs` |
| `target-features`, implied features and featured clones (fork `wip/llvm-simd`, `features.rs`, `emit/placement.rs`) | ~370 lines of Rust | the implication table and `-march` baselines are copied from LLVM and rustc by hand; a missing implication only costs speed, an extra one could put an instruction in code that runs where it is absent. A clone carries its caller's features only on paths that start in that caller |
| `pclmulqdq` and `pmull64` for carry-less products (fork `wip/llvm-simd`, `emit/carryless.rs`) | ~75 lines of Rust | the low and high halves of `llvm.x86.pclmulqdq` with selector 0 and `pmull64` are the polynomial product; at `u128` it is used only when both high halves are 0, otherwise the runtime function |
| `cpuid` and `xgetbv` as inline assembly (fork `wip/llvm-simd`) | ~60 lines of Rust | saves `rbx` as rustc's `__cpuid_count` does; its four results must land in `CpuidResult`'s fields by MIR's layout |
| `rattle mir`'s `.references` file | ~120 lines of Rattle | names each `&T` and `&mut T` parameter and its pointee; the emitter checks it against the MIR before it trusts it. A proved build takes it from outside the verdict |
| `decode::whole_program` and `sha256.rs` | ~120 lines of Rust | read the verdict's `MirFile` and check its SHA-256 against the one recorded when the verdict passed |
| `runtime.c` | ~600 lines of C | syscalls, threads and their teardown, futex, TLS, guard pages and the overflow handler, `fmod`, bit operations and SHA-256 steps, outside `logic/semantics` |
| `runtime/compiler-rt/` | ~2,000 lines of C | LLVM's own 128-bit division and float-conversion builtins, unchanged |
| `library.sh` | ~80 lines of Bash | builds the release standard library with the steps Bazel runs, without debug assertions |
| `qemu-aarch64` | | AArch64 values and control flow are tested under emulation; only `scripts/arm-hardware.sh` runs on hardware |
| kernel syscall tables | | `system_calls.rs` is generated from the host's headers |

The layout port is the riskiest piece: a mismatch would corrupt data silently. The differential
tests exercise it through niche-tagged enums, `Option<&T>`, `Result` and `HashMap`. It should get
its own test, comparing `size_of` and tag placement for every type in std against
`compiler/backend/abi/layout`.

## Next

1. **Proofs for the open items above:** poison is a fault (`nsw`/`nuw`), projections in bounds
   (`inbounds`), the stack-overflow abort point, closed-world tables, and the `SeqCst` mapping
   with `volatile`.
2. **Port the tool into the fork as `compiler/llvm`, in Rattle,** behind a `rattle llvm` step,
   keeping this Rust version as the oracle until they agree.
3. **`bench/generic_dispatch.rs`,** where `rustc -O` leads by its static phase. It waits on the
   `split_first_mut` lemma above.
4. **The last two table shapes** (generic arguments and constants read from a runtime table) and a
   C-ABI `extern "C"` path.
5. **`Relaxed` as rustc emits it** (`ldr`/`str` on AArch64, not `ldar`/`stlr`). A new MIR
   ordering would change `compiler/backend`, and a side file naming atomics by position could not
   be checked against the MIR, so a lowering change would silently weaken the wrong operation.
   Instead, core has `#[inline]` `relaxed_load`, `relaxed_store`, `relaxed_swap`,
   `relaxed_exchange` and `relaxed_fetch_add` (`library/core/src/sync/atomic/plain.rt`), which
   Rust's `Ordering::Relaxed` calls. Their bodies are the acquire/release intrinsics, so MIR, its
   proofs and the backend are unchanged. `mir-llvm --machine weak` recognizes them by path
   (`CORE_RELAXING` in `tools/mir-llvm/src/weak.rs`) and weakens them:

   | Relaxed | Default, `--machine acquire-release` | `--machine weak` |
   |---|---|---|
   | load | `acquire` | `acquire` |
   | store | `release` | `monotonic` |
   | `swap`, `fetch_add` | `acq_rel` | `acquire` |
   | compare-exchange | `acq_rel` / `acquire` | `acquire` / `acquire` |

   Under `weak`, core's four fence functions also take LLVM's `fence` of their ordering.
   `danger build --backend llvm --machine weak` passes the flag on. No weakening refines the
   acquire/release machine (below), so `weak` is only for a build whose semantics include `Weak`.
   Core's spec for these functions promises neither acquire nor release (`IsRelaxedStep` in
   `library/core/specs/Threads/Atomic.antt`), since code verified under such a promise would race
   on AArch64, and Danger's checker would inherit the gap. What is open is a lemma for the proof
   track. The lemma as first planned, that LLVM's `monotonic` refines that new `Relaxed` row, is false
   (`proofs/src/Relaxed.antt`). Rattle's machine forbids load buffering whatever the ordering:
   an access's number is its place in the run, and a read takes only a message already written
   (`the_machine_has_no_reads_from_cycle`). `monotonic` allows load buffering, and so do
   AArch64's plain `ldr` and `str` (`monotonic_allows_load_buffering`,
   `plain_ldr_and_str_allow_load_buffering`). So a program Rattle proves never shows
   `r0 = r1 = 1` could show it. One fact about the compiled code closes the gap: each relaxed
   load is ordered before every later write of its thread. From `aarch64.cat`'s facts (`ob`
   acyclic, external reads-from in `ob`, internal reads after their writes in program order),
   that leaves no execution with a cycle in program order and reads-from
   (`ordering_loads_before_later_writes_forbids_every_reads_from_cycle`). Three lowerings give
   it: `ldapr` for relaxed loads, `stlr` for relaxed stores, or `ldr` followed by a branch on
   the loaded value, which is RC11's mapping for ARM (Lahav et al., PLDI 2017). The branch must
   be inline assembly after the `monotonic` load, so LLVM cannot remove it. That LLVM keeps the
   assembly where it stands is the assembly's contract, not proved. Message passing through
   `fence release` and `fence acquire` (`dmb ish`, `dmb ishld`) keeps its order
   (`fences_forbid_stale_message_passing`). Each such execution also has an execution order that
   extends program order and reads-from (`every_mapped_execution_has_an_execution_order`).
   Through those fences it satisfies C11's coherence with views, `hb ; eco` irreflexive
   (`happens_before_never_meets_coherence_backwards`). Each hypothesis taken from `aarch64.cat`
   has a herd7 litmus test, rerun by `proofs/litmus/check.sh`. Rattle's machine has no relaxed mode
   yet: fork 99b4c7d17's `relaxed_row` is a law over the `acquire_release` step. So `str` stores
   do not refine today's machine (`MP2W+po+ldaprs.litmus` against
   `the_machine_forbids_stale_data_after_the_flag` in `proofs/src/Views.antt`). Either the
   machine gains `Weak`'s relaxed mode, or relaxed stores become `stlr`
   (`MP2W+stlr+ldaprs.litmus`). `docs/proof-track.md` states both forms.

   For the second form, `proofs/src/Replay.antt` proves that `Relaxed` lowered as acquire/release
   refines today's machine. Loads are `ldapr` or `ldar`, stores `stlr`, read-modify-writes `acq_rel`
   (`swpal`, `ldaddal`, `casal`) and fences `dmb ish`; plain accesses stay `ldr` and `str`. Take an
   execution whose order relation is acyclic. That relation is `po`, `rf` and `ob` between fences.
   The execution then has an order in which each step is legal on the machine, or the step is a
   plain access's race, which the machine reports as a fault
   (`every_ra_execution_replays_on_the_machine`). The order relation is acyclic whenever
   reads-from joins atomic accesses only. A read-modify-write must be `acq_rel`: after a plain
   `str`, herd7 shows stale data behind a flag set by `swpa` or `ldadda` (`MP+str-swpa+ldaprs`,
   `MP+str-ldadda+ldaprs`: Sometimes), and never behind `swpal` or `ldaddal`. Any execution replays
   on the machine up to its first read whose source comes later. That read races with its source
   (`every_execution_replays_up_to_a_plain_race`, `a_read_from_later_is_a_race`). Open: from that
   race, a faulting machine run of the same program. It assumes a thread semantics that respects
   `addr`, `data` and `ctrl` dependencies; see the second form in `docs/proof-track.md`.

   herd7 7.56.3 checked each verdict on the tests in `proofs/litmus/`, built from source on the
   build host with `herd.exe -set-libdir herd/libdir -model aarch64.cat T.litmus`:
   - `LB`: Sometimes. `LB+ctrls`, `LB+ldaprs` and `LB+stlrs`: Never.
   - `MP`: Sometimes. `MP+dmb.ish+dmb.ishld`: Never.
   - With `-model` set to `c11_simp.cat`, `c11_partialSC.cat` or `c11_orig.cat`, `LB-C` is
     Sometimes. With `rc11.cat` it is Never.

   Still open: that every AArch64 execution of the lowered code is a run of Rattle's machine with
   the relaxed row. That needs a linear order of program order and reads-from, which the theorem
   above gives, and that each read's message is one its thread's view allows. The views the fences
   carry must then match `ob`'s barrier edges.

   So without `--machine weak`, and without an `atomic_order` proof fact for the function, a Rust
   `Relaxed` atomic is lowered as acquire/release: a load `acquire`, a store `release`, a
   read-modify-write `acq_rel` and a compare-exchange `acq_rel` and `acquire` (`AtomicOrder` in
   `tools/mir-llvm/src/emit.rs`). The store must release: with a plain `str` flag, AArch64 shows
   `y = 1, x = 1` after `x = 1; x = 2; y = 1`, which the machine forbids (`MP2W+po+ldaprs`), and
   `stlr` forbids it (`MP2W+stlr+ldaprs`). A read-modify-write's write must release for the same
   reason: `aarch64.cat` orders earlier writes before a write only through a release, and the
   write of an `acquire`-only `ldadda` or `stxr` is not one. That case, the flag set by `ldadda`, is
   reasoned from the model, not yet run through herd7.
   `tools/mir-llvm/tests/release_stores.sh` builds the MP2W test with Rust `Relaxed` atomics for
   AArch64, fails on any atomic store weaker than `release` or any `monotonic` atomic, requires
   `stlr`, and runs it under `qemu-aarch64`, which shows only that it runs, since qemu keeps the
   host's stronger order. `llc-19 -O3` gives, for a relaxed load, store and `fetch_add`:

   | Target | `rustc -O` | `mir-llvm` |
   |---|---|---|
   | `armv8-a` with outline atomics, the default | `ldr`, `str`, `bl __aarch64_ldadd4_relax` | `ldar`, `stlr`, `bl __aarch64_ldadd4_acq_rel` |
   | `+rcpc` or `neoverse-n1` | `ldr`, `str`, `ldadd` | `ldapr`, `stlr`, `ldaddal` |
   | x86-64 | `movl`, `movl`, `lock xaddl` | the same |

   That is the cost on AArch64: `ldar` or `ldapr` and `stlr` where rustc emits `ldr` and `str`, and
   the helpers' or LSE's acquire-release forms. x86-64 pays nothing.

   The default target stays the baseline, which is what rustc's `aarch64-unknown-linux-gnu`
   assumes, because `ldapr` faults on a core without RCpc such as Cortex-A72 (Raspberry Pi 4) or
   Graviton1. `compile.sh --target-cpu NAME` and `--target-feature +rcpc` opt in, as rustc's
   `-C target-cpu` and `-C target-feature` do. `tools/mir-llvm/tests/rcpc.sh` checks it: the
   default build of `store_buffering.rs` has no `ldapr`, the `+rcpc` build has 249 and the
   `neoverse-n1` build 248, and the `+rcpc` build prints what the default build prints under
   `qemu-aarch64`. qemu shows that `ldapr` runs, not the ordering, since it runs AArch64 threads
   with the host's stronger order.

   **The AArch64 default is rustc's.** rustc's `aarch64-unknown-linux-gnu` is v8.0 with
   `+outline-atomics`, and so is `compile.sh`'s default: `-march=armv8-a -moutline-atomics` for
   the program, the runtime and the unwinder. Every read-modify-write and compare-exchange calls
   one of compiler-rt's `__aarch64_*` helpers, vendored from llvmorg-19.1.7 as
   `runtime/compiler-rt/aarch64/lse.S` and built by `runtime/outline_atomics.sh`, which takes
   LSE's instruction when `__aarch64_have_lse_atomics` is set and an exclusive pair otherwise.
   libc sets that flag in rustc's programs; here `rattle_start` sets it from `AT_HWCAP`'s
   `HWCAP_ATOMICS` bit. So a binary runs on Cortex-A72 and Graviton1 and uses LSE where the core
   has it. Against `rustc -O` on the same operations, the default code is the same in kind:

   | Operation | `rustc -O` | `mir-llvm`'s default |
   |---|---|---|
   | `Acquire` load, `SeqCst` load | `ldar` | `ldar` |
   | `Release` store | `stlr` | `stlr` |
   | `AcqRel` `fetch_add` | `bl __aarch64_ldadd8_acq_rel` | `bl __aarch64_ldadd8_acq_rel` |
   | `SeqCst` `swap` | `bl __aarch64_swp4_acq_rel` | `bl __aarch64_swp4_acq_rel` |
   | `compare_exchange` | `bl __aarch64_cas8_acq_rel` | `bl __aarch64_cas8_acq_rel` |

   The one difference is the relaxed row above: rustc's `Relaxed` is `ldr`, `str` and the `_relax`
   helpers, and Rattle's is `ldar`, `stlr` and the `_acq_rel` helpers, which is what the machine
   allows. `--target-cpu` or `--target-feature +lse` gives inline LSE, as in rustc. Under
   `qemu-aarch64 -cpu cortex-a72`, which has no LSE and would fault on one, and under `-cpu max`,
   `store_buffering`, `mpmc`, `threads` and `many_threads` exit 0 and print the same, and their
   only LSE instructions are inside the helpers. `differential.sh` over the 46-program corpus
   agrees with the interpreter on AArch64 under both CPUs, with no LLVM failure.
6. **A layout test** that compares `size_of` and tag placement for every std type against
   `compiler/backend/abi/layout`.
7. **Real AArch64 hardware** for timing. qemu gives correctness, not speed.
8. **PGO is not cheap.** compiler-rt's profile runtime needs libc, and the runtime is
   freestanding. It needs a freestanding profile writer first.
