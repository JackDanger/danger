# Proof track: what the LLVM back end assumes and how each assumption becomes a theorem

An LLVM release build carries a Rattle verdict ([power.md](power.md), "No guarantee lost"), but
mir-llvm adds claims the verdict does not cover. Each section names one, states the obligation
against `logic/semantics` in the fork, and says how it gets proved. Paths are in the fork under
`rattle/` unless they start with `docs/`.

## Place projections and `inbounds`

`getelementptr inbounds` would let LLVM vectorize `bench/generic_dispatch.rs`
([llvm-backend.md](llvm-backend.md), open lemma 5). The lemma that would allow it is false under
the current semantics:

- `with_place` (`logic/semantics/denotation/src/Expressions.antt`) computes a field or index
  projection by plain arithmetic (`offset_by`) and never checks the base pointer.
- `address_of` takes a place without touching memory.
- A load or store needs only its own bytes inside one live block (`memory/src/Memory.antt`).

So a proved program may load `(*(p as *const S)).y` where `p` points 8 bytes before an 8-byte
block that holds exactly `y`. MIR allows that load, but `gep inbounds p, 0, 1` is poison.

Two statements are possible. The LLVM agent picks one, through the coordinator, before either is
proved:

1. **`ProjectionFaults`, a semantics change.** `field_of` and `element_of` fault unless
   `[base, base + size_of(base type))` lies in one live block, or the size is 0. Then `inbounds`
   on field and index projections, never on `Offset`, which wraps, follows from the absence of
   faults. The cost is that every raw-pointer proof in the library has to discharge it.
2. **`AccessedNoWrap`, provable now.** In a run with no fault, a projection whose result is
   loaded or stored has `base.address + offset + size ≤ address_space`. That justifies GEP
   `nuw` (or `nusw`), not `inbounds`. Measure whether `nuw` alone recovers `generic_dispatch`
   before choosing option 1.

Run LLVM 19 to check its rules for a zero-offset `inbounds` before stating either one.

### The slice iterator's step: `with_addr_inbounds`

`IterMut::next` steps through `split_first_mut`, whose
`with_addr(first, addr(first) + size_of::<T>())` (`library/core/src/slice/patterns.rt`) is the
`WithAddr` that keeps `generic_dispatch` from vectorizing ([llvm-backend.md](llvm-backend.md),
lemma 5). `split_last_mut` and the two `front * size_of::<T>()` steps in the same file have the
same shape. `with_addr` may move a pointer anywhere (`Intrinsics.antt`, "Only an access has to be
inside its block"), so marking these steps by function path would need a meta-theorem over every
run of a proved program, and would break silently when a function is renamed or inlined. The
statement to prove is a new intrinsic instead:

- **`with_addr_inbounds(p, a)`** gives `p` moved to `a` when `p` is `to_block b`, `b` is live, and
  `a` lies in `b` or one past its end, or when `a` is `p`'s own address. Otherwise it is undefined,
  like `distance`. It performs on memory, since it reads `b`'s range.
- **Its rule** asks for ownership of the place stepped over. `find_bytes`
  (`logic/sep/src/State/Accessing.antt`) bounds a block by the first and last owned byte, and an
  owned place owns every byte of its size, padding included (`remainder` in
  `logic/ownership/src/Place.antt`). So owning element 0 of a slice puts `start + size_of T` in
  the block or one past it, and owning element `len - 1` puts its own start in the block.
- **The interpreter checks it, and mir-llvm emits `getelementptr inbounds nuw`** for the
  intrinsic wherever it appears, with no path matching. The four steps in `patterns.rt` switch to
  it.
- **The trust it adds is one fact about mir-llvm's lowering:** each LLVM allocated object
  contains a whole Rattle block. `map_pages` is the only allocation, so a block is a whole mapped
  region, and each stack local is its own `alloca`. Marking an allocator's chunks `noalias` or
  `allockind` would make each chunk its own LLVM object and break this, so that lowering must
  keep chunks out of it.
- **LLVM 19 makes a zero-offset `inbounds` defined for any pointer,** which is what the
  `a = p.address` case and zero-sized `T` rely on. Check it with `opt-19` before relying on it.

The intrinsic is a change to `compiler/syntax`, the interpreter and mir-llvm, so their owners
make those parts. The library's lemma and the four call sites are the proof track's.

## Every `SeqCst` operation as `volatile`

The emitter marks each `SeqCst` load, store, read-modify-write and compare-exchange `volatile`
instead of adding fences ([llvm-backend.md](llvm-backend.md), "Every `SeqCst` operation is
`volatile`"). The obligation: the target's instructions for a `SeqCst` operation on any address
implement `before_seq_cst` and `after_seq_cst` (`logic/semantics/machine/src/World.antt`). That
is, the operation learns the global fenced view before it reads, and publishes the thread's view
after it writes.

The plan, in order:

1. **Write Rattle's model as a `cat` file.** Translate `World.antt`'s rules for `SeqCst`,
   `AcquireRelease` and fences into a herd7 `cat` model, `rattle.cat`.
2. **Check bounded cases with the tool.** Generate litmus tests with diy7: up to 4 threads and 3
   locations, with `SeqCst` on different addresses, `SeqCst` on a local used as a fence, SB, MP,
   IRIW and 2+2W. For each one, check that every outcome x86-TSO (`x86tso.cat`) and ARMv8
   (`aarch64.cat`) allow under the emitted instructions is also allowed by `rattle.cat`:
   `xchg`, `lock` forms and `mov` on x86-64; `stlr`, `ldar` and LSE `al` read-modify-writes on
   AArch64. This is the outside fact, checked by running the tool, as Danger's rules require.
3. **State the mapping theorem in AnTT, then prove it.** The x86-64 case follows the standard
   argument: a locked instruction drains the store buffer, and TSO needs nothing more for a load.
   The AArch64 case follows the published proofs that this mapping is correct for RC11's `SC`
   accesses, plus a lemma that Rattle's fenced view is no stronger than RC11's `SC` order.
4. **Prove LLVM keeps every `volatile` atomic.** LLVM's LangRef does not promise that a
   `volatile` access is never deleted, merged or reordered against another `volatile` one. So
   keep a FileCheck test per pattern from step 2 that compiles at `-O3` and checks the
   instructions stay in order. A theorem would need a model of LLVM, which is out of scope.

## `Relaxed` without load buffering

MIR's atomics are acquire/release or `SeqCst`. Core's spec has a row that promises neither
acquire nor release, so code can be proved against it before mir-llvm lowers anything more
weakly:

- **`relaxed_row`** (`library/core/specs/Threads/Atomic.antt`, `MayRelax`) is a third way to
  call `load`, `store`, `swap` and `fetch_add`. Its law gets the value's invariant at the
  writer's view W, but not `fseen W`, so a relaxed read acquires nothing. An operation that writes
  may keep only `pure` invariants, facts about the value alone, so a relaxed write releases
  nothing either. It has no History form, because a History row hands out message views.
- **`by_relaxing`** (`library/core/proofs/Concurrency/Atomic/Invariants.antt`) proves the row of
  today's bodies: the acquire/release step gives the relaxed law's hypothesis by forgetting
  `fseen W`.
- **`fence`** (`library/core/src/sync/atomic.rt`) calls `acquire_fence`, `release_fence` or
  `acquire_release_fence` for those orderings. Under Rattle's machine each is empty, as every
  access already acquires and releases. For mir-llvm they become `fence acquire`, `release` and
  `acq_rel`, which `llc-19 -O3` compiles to no instruction on x86-64 and to `dmb ishld`,
  `dmb ish` and `dmb ish` on AArch64.

The row weakens views only. Rattle's machine numbers accesses in execution order and reads only
written messages, so it has no load buffering for any ordering
([`proofs/src/Relaxed.antt`](../proofs/src/Relaxed.antt), `the_machine_has_no_reads_from_cycle`),
and the row keeps that. LLVM's `monotonic` and AArch64's plain `ldr` allow load buffering
(`monotonic_allows_load_buffering`, `plain_ldr_and_str_allow_load_buffering`), so a relaxed load
is never lowered as bare `monotonic`. The lowering the row is stated against:

| Relaxed | LLVM | AArch64 |
|---|---|---|
| load | `acquire` | `ldapr` with RCpc, else `ldar` |
| store | `monotonic` | `str` |
| `swap`, `fetch_add` | `acquire` | LSE `swpa`, `ldadda` |
| fence | as above | `dmb ishld`, `dmb ish` |

Each load is ordered before its thread's later writes, which forbids every reads-from cycle
(`ordering_loads_before_later_writes_forbids_every_reads_from_cycle`). herd7 agrees on
`proofs/litmus/LB+ldaprs.litmus` (`ldapr` loads, plain `str` stores), on `LB+ldaddas.litmus` and
`LB+swpas.litmus` (never observed, where `ldadd` and `swp` without acquire allow it), and on the
fence tests. x86-64's code is the same as today's.

Let `Weak` be Rattle's machine (`logic/semantics/machine`) with one more access mode, relaxed. Its
accesses are still numbered in execution order, and:

- a relaxed load may read any message of its location no older than the thread's view of that
  location, and joins no view;
- a relaxed store or read-modify-write adds a message whose view is empty;
- a fence of the three orderings joins and publishes views as C11's do.

mir-llvm lowers `relaxed_*` this way only once both theorems hold:

1. **Adequacy over `Weak`.** For every program proved with core's rows, `relaxed_row` included,
   each run of `Weak`, where a `relaxed_row` call takes a relaxed step, is free of faults and
   races and ends in its postcondition. This is the existing adequacy theorem, restated over
   `Weak`.
2. **Mapping.** Every execution that `aarch64.cat` allows for mir-llvm's output under the table
   above is a run of `Weak`. `Relaxed.antt` proves the part that rules out reads-from cycles. The
   open part is that such an execution keeps `Weak`'s view rules: coherence per location, and
   the views fences join and publish.

Core's `relaxed_load`, `relaxed_store` and `relaxed_fetch_*` come with that change: each calls its
method with `Ordering::Relaxed` and promises only `relaxed_row`.

## `noalias`, `readonly` and `dereferenceable`: Tree Borrows

Each attribute comes from a `.references` header that the trusted compiler writes, but no proof
checks. mir-llvm matches a header only on the erased parameter types. The emitter's attributes then
assume the code obeys Rust's aliasing rules, which MIR's semantics does not state. The plan, in
order:

1. **Check the facts against proved data.** mir-llvm should check a header's `s`/`u` letters and
   pointee sizes against the verified MIR's types, and the verdict's `--mir` should carry the
   headers so that they come from the same run as the theorems. This removes the trust in the
   files and leaves the aliasing rule. That is the LLVM agent's change, in `tools/mir-llvm` and
   `compiler/driver/src/references.rt`.
2. **Find violations by running the code.** Give the interpreter Tree Borrows' rule for function
   arguments as an optional check, `rattle interpret --tree-borrows`:
   - each `&mut` argument is a protected Unique tag for the call;
   - each `&T` argument with a `Freeze` pointee is a protected Frozen tag;
   - an access through any pointer not derived from the tag, while the call runs, faults.

   Run the library's tests and `tools/mir-llvm/differential.sh` under it, so that it finds where
   the library's `unsafe` code breaks the rule.
3. **Make it an obligation of the theorem step.** Add the protector rule to `logic/semantics` as
   ghost state: a tag tree per allocation, and protectors per frame. Make it an obligation only
   for functions whose header gets an attribute. Safe code should discharge it with `auto`,
   because its pointers are derived from its arguments. The library's `unsafe` code gets proofs,
   or loses the attribute where it can't.
4. **Then remove the assumption from power.md.** At that point the LLVM verdict trusts only what
   a Rattle verdict trusts, plus mir-llvm, `runtime.c` and clang.

`--no-alias-attributes` drops every attribute in the meantime. It costs `word_frequency` 203 ms
against 132 ms ([llvm-backend.md](llvm-backend.md), benchmark table), and a release binary's speed
is never traded away, so release builds keep the attributes and power.md states the assumption.
