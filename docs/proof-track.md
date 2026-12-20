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
inside its block"), and nothing in the semantics faults when a step leaves its block, so a verdict
says nothing about it yet. Walking by index instead doesn't help: with `generic_dispatch`'s two
`iter_mut` loops written as `values[i]` loops, LLVM's `-O3` IR has the same 9 `<4 x i64>`
operations, against 154 with `inbounds` on the step.

A new MIR intrinsic, faulting or only flagged, would need every verified back end's lowering
proofs to change, and the back ends would no longer match upstream's byte for byte. The statement
instead goes through a contract and one theorem:

- **`core::ptr::with_addr_inbounds(p, a)`** is `#[inline]`, and its body is `with_addr(p, a)`.
  Its contract borrows, and gives back, a share of the bytes from `p` up to `a` (or of the places
  there; an owned place owns its padding, `remainder` in `logic/ownership/src/Place.antt`). The
  four steps in `patterns.rt` call it, and their proofs already hold those elements.
- **The claim lists the functions.** `Claim` gains `steps : List FunctionId`, which the compiler
  fills with `with_addr_inbounds`'s instances, as it fills `limit`. Listing a function whose
  contract doesn't give the fact only makes the proof fail.
- **`IsCorrect` gains `keeps_steps`:** at every reachable state, a thread about to call a listed
  function with `[ptr p, usize a]` has `p` and `a` in one live block `b`, with `p`'s provenance
  `to_block b`: `start ≤ min(p, a) ≤ max(p, a) ≤ start + size`, every byte from `min(p, a)` up
  to `max(p, a)` mapped, since a heap block may have unmapped pages (`memory/tests/src/Blocks.antt`),
  and `size ≤ isize::MAX`, so the offset doesn't wrap as an `i64`. Or `a` is `p`'s address.
- **Core's lemma states only that the precondition owns those bytes.** Adequacy applies
  `find_bytes` (`logic/sep/src/State/Accessing.antt`) once, so core's proofs don't depend on how
  memory is represented. The hard part is in adequacy: `seat_fact` (`Adequate/Books.antt`) drops
  the memory state, so a variant must keep it and show that a call node's rule holds the callee's
  precondition, read through the thread's view.
- **mir-llvm marks `inbounds` by id, never by path:** only in a function whose id is in the
  verdict's `steps` and whose MIR body is exactly `WithAddr` of its two parameters. Its lowering
  must keep each Rattle block one LLVM object: each stack local its own `alloca`, and an
  allocator's chunks never marked `noalias` or `allockind`. Check LLVM 19's rule for a zero-offset
  `inbounds` with `opt-19`.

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
   above is a run of `Weak`. `Relaxed.antt` proves three parts of it from `aarch64.cat`'s facts:
   - **No reads-from cycle.** Program order with reads-from is acyclic
     (`ordering_loads_before_later_writes_forbids_every_reads_from_cycle`).
   - **An execution order.** Any finite set of events under a decidable acyclic relation has a
     duplicate-free list of them that puts every edge's source first
     (`every_finite_acyclic_relation_has_a_linear_extension`), so each execution has an order that
     extends program order and reads-from (`every_mapped_execution_has_an_execution_order`).
   - **Views.** In C11's terms, `hb ; eco` is irreflexive, where `hb = (po ∪ sw)+` and
     `sw = [F_rel]; po; rf; po; [F_acq]`
     (`happens_before_never_meets_coherence_backwards`). This needs only coherence per location,
     acyclic `ob`, external `rf`, `co` and `fr` inside `ob`, and the `bob` edges of `dmb ish` and
     `dmb ishld`. It does not need `ldapr`.

   Each hypothesis that comes from `aarch64.cat` has a litmus test whose herd7 verdict witnesses
   it, and `proofs/litmus/check.sh` fails when a verdict drifts (`proofs/README.md` pairs them).

   `Weak` is not in Rattle yet. Fork 99b4c7d17 adds `relaxed_row` as a law over the machine's
   existing `acquire_release` step; the machine itself (`perform_atomic`) still makes every read
   `learn` its message's view and every write publish the thread's view. Without the relaxed mode,
   the table's `str` stores do not refine the machine: when T0 stores `x = 1`, `x = 2`, `y = 1` and
   T1 reads `y` then `x` with `ldapr`, herd7 allows `y = 1, x = 1`
   (`proofs/litmus/MP2W+po+ldaprs.litmus`), and a replay of the machine's rules forbids it
   ([`proofs/src/Views.antt`](../proofs/src/Views.antt),
   `the_machine_forbids_stale_data_after_the_flag`). The corrected statement has two forms:
   - **With `Weak`.** Add the relaxed mode above to `logic/semantics/machine`, then prove that an
     execution with such an order and such views replays as a run of `Weak`. The fork's machine
     fence is the global `after_fence`, not C11's acquire and release fences, so the relaxed mode
     needs C11's fences beside it.
   - **Without `Weak`.** Lower relaxed stores to `stlr`, so that the machine's `acquire_release`
     step is what runs. herd7 forbids the outcome then (`MP2W+stlr+ldaprs.litmus`). The open
     lemma is that every such execution replays as a run of today's machine. It costs `stlr`
     wherever `str` would do.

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
