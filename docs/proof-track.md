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

- **`core::ptr::with_addr_inbounds<#[may_dangle] T>(start, address)`** (`library/core/src/ptr.rt`)
  is `#[inline]`, and its body is `with_addr(start, address)`. Its contract takes and gives back the
  places of `models` from `start` (`values_at`; an owned place owns its padding, `remainder` in
  `logic/ownership/src/Place.antt`), asks `index ≤ length models` and
  `address ≡ element start index`, and ensures `result ≡ element start index`. `split_first_mut`
  and `split_last_mut` call it: their proofs (`Sequences/Slice/Matching.antt`) open the `&mut`
  borrow over the elements they step across, pass those places, and close it again. `middle` and
  `middle_mut` still step with `with_addr`.
- **The verdict lists the functions beside the claim.** `KeepsSteps program main steps`
  (`logic/guarantees/src/Steps.antt`) is its own statement, because 92 files build a `Claim`
  record and the examples pin theirs by `refl`. `Callee.id` names the generic item, so one id
  covers every instance. `with_addr_inbounds` is lang item `with_addr_inbounds`; `claims.rt` gives
  it an `IsStepOf` claim (`logic/generated/src/Source/Claims.antt`), which core proves as
  `ptr-with_addr_inbounds-step`, and `rattle verdict --mir` lists the ids of those claims after the
  hints: a compact count, then each id as a u64 LE, before the checksum.
- **`KeepsSteps`:** at every reachable state, an awake thread about to call a listed function with
  `[ptr p, usize a]` has `a` equal to `p`'s address, or `StaysInside`: `p`'s provenance names a
  live block, every address in `[p, a)` is mapped there (a heap block may have unmapped pages,
  `memory/tests/src/Blocks.antt`), and `2 * (a - p) < 2^64`, so the offset fits an `isize`. Steps
  only go forward, so `a ≥ p`.
- **Adequacy proves it from the step's precondition.** `steps_stay` (`logic/sep/src/Proofs/Adequacy.antt`)
  needs only that `machine_state w n ∗ L.pre me i z` gives `Stays` for a listed call, and gets
  the rest from `call_fact` (`Adequate/Limits.antt`), which keeps the memory state that
  `seat_fact` drops. `owned_step` (`logic/sep/src/State/Blocks/Exposing.antt`) gives `StaysInside`
  from bytes owned at a pointer, by `owned_block` per byte, and `machine_step_stays`
  (`logic/types/src/Slice/Steps.antt`) from the places of the first `index` elements. The
  contract asks `IsSize (index * size_of T)`, which slice callers discharge from the layout. What
  remains is the theorem that turns each crate's `IsStepOf` into `steps_stay`'s hypothesis for the
  linked program, as `logic/contracts/src/Limits.antt` does for limits, and a verdict statement
  that includes `KeepsSteps` for the listed ids.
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
   - **Without `Weak`.** Lower `Relaxed` as acquire/release, so that the machine's
     `acquire_release` step and its global fence are what run:

     | Relaxed | LLVM | AArch64 |
     |---|---|---|
     | load | `acquire` | `ldapr` with RCpc, else `ldar` |
     | store | `release` | `stlr` |
     | `swap`, `fetch_add` | `acq_rel` | LSE `swpal`, `ldaddal` |
     | `compare_exchange` | `acq_rel` | LSE `casal` |
     | fence | `seq_cst` | `dmb ish` |

     [`proofs/src/Replay.antt`](../proofs/src/Replay.antt) proves this refines today's machine.
     It covers loads, stores, read-modify-writes, fences and plain `ldr`/`str`.
     `every_ra_execution_replays_on_the_machine` takes an execution that keeps the `RaExecution`
     facts, with the order relation decidable and acyclic. That relation is `po`, `rf` and `ob`
     between fences. The execution then has an order in which every step is legal on the machine:
     - a read's message was written earlier;
     - a read passes only messages its thread hasn't seen (`message_at_age`);
     - a write goes after every write its thread has seen (`insert_message`);
     - no write lands between an update and the message it read (`is_update`).

     A plain access that would pass a seen write instead fails `record_access`'s race check. That
     is the machine's fault, not a stuck step. Seen writes are never passed for two reasons. The
     machine's view (`learn`, `record_access`, `after_fence`) holds only accesses that happen
     before the step through `po` and reads-from between atomics. Or it holds accesses that reach
     a fence that some later fence follows in the order. In the second case passing one would give
     `ob` from the later fence back to the earlier.

     Each access has a read port and a write port in `ob`, so a read-modify-write is one machine
     access but two `aarch64.cat` events. The facts are each tested by herd7 in
     `proofs/litmus/check.sh`:
     - coherence per location;
     - `rfe`, `coe` and `fre` in an acyclic `ob`;
     - `[A|Q]; po` from atomic reads, and `po; [L]` into atomic writes;
     - the read-to-write order inside an `acq_rel` update;
     - atomicity (`2RMW+ldaddals`);
     - `dmb ish` on both sides (`SB+dmb.ishs`, `LB+dmb.ishs`, `MP+dmb.ishs`, `2+2W+dmb.ishs`).

     The order relation is acyclic whenever reads-from joins atomic accesses only
     (`the_execution_order_has_no_cycle_when_reads_from_is_atomic`). The machine replays in
     `proofs/src/Views.antt` check the shapes against herd7:
     - `MP2W+stlr+ldaprs`: the machine allows exactly herd7's four states;
     - store buffering across `dmb ish` is forbidden, and allowed without it;
     - `W+dmb.ish+dmb.ish-ldapr` (Sometimes): a fence that runs later may still miss a write.

     An update's write must release: after a plain `str`, a flag set by `swpa` or `ldadda` shows
     stale data (`MP+str-swpa+ldaprs`, `MP+str-ldadda+ldaprs`), and `swpal` and `ldaddal` never do.

     Plain accesses close per execution. Every `aarch64.cat`-consistent execution has an order (`po`,
     reads-from between atomics, and `ob` between fences, acyclic with no hypothesis) in which every
     step is legal on the machine (`every_execution_replays_up_to_a_plain_race`). The run of the steps
     before the first read whose source comes later reproduces the execution's reads. That read and
     its source are a race: one is plain, and neither happens before the other
     (`a_read_from_later_is_a_race`). Every `po ∪ rf` cycle, as in plain load buffering (`LB`,
     Sometimes), has such a read (`every_reads_from_cycle_reads_from_later`).

     Open: the program-level step from that race to a machine run that faults. It needs a thread
     semantics, which these proofs do not model. Assumed, not proved: a thread whose earlier reads
     returned the same values performs the same next access; and an access that no read reaches
     through `addr`, `data` or `ctrl` is performed whatever that read returned. With those, a run
     that pauses the reading thread before the race can bring the writer to its write, and the
     second of the two accesses fails `record_access`'s race check. This form costs `stlr`
     wherever `str` would do.

Core's `relaxed_load`, `relaxed_store` and `relaxed_fetch_*` come with that change: each calls its
method with `Ordering::Relaxed` and promises only `relaxed_row`.

## `Weak`: relaxed mode and C11 fences (design)

This is the design for form (a) above. It lets mir-llvm lower relaxed stores to plain `str`
without `stlr`. Until it is proved, mir-llvm lowers them to `stlr` (form (b)). Fork `rattle-lemmas`
is the base: `logic/semantics/language/src/Syntax.antt`, `logic/semantics/machine/src/History.antt`
and `World.antt`.

### Machine

- **Orderings.** `Ordering` becomes `relaxed | acquire_release | seq_cst`. The `fence` intrinsic
  takes a `FenceKind`: `acquire | release | acquire_release | seq_cst`. Today's `fence` becomes
  `fence seq_cst`. Core's `acquire_fence`, `release_fence` and `acquire_release_fence`
  (`library/core/src/sync/atomic.rt`, 06fefca26) call the matching intrinsic instead of having
  empty bodies.
- **Three more views per thread** in `History`, beside `views`, which stays the thread's
  happens-before view and is what race checks read:
  - `observed : ThreadId → View` holds the writes the thread has read or made at each location.
    `message_at_age` and the futex `wait` check against `join views observed`, so a thread never
    reads a message older than one it has read (CoRR) without happening after the message's
    writer. As in ORC11's split of views, every view that the machine passes along is a pair: a
    happens-before part, which joins into `views`, and a coherence part, which joins into
    `observed`. A `Message` carries both. An acquire read and an acquire fence join both parts,
    and a release write or release fence publishes both. So a thread that relaxed-reads `x` and
    then releases passes on what it has read of `x`, as C11 and AArch64 require
    (`rfe; bob; rfe; bob; fre` is a cycle).
  - `released : ThreadId → View` is the thread's view at its last release fence. It is always a
    subset of `views`.
  - `pending : ThreadId → View` joins the message views of what its relaxed reads have read since
    its last acquire fence.
- **The relaxed step** in `perform_atomic`. Coherence (`insert_message`, `is_update`) and
  `record_access` are as today, so relaxed accesses are still atomic and still race-checked
  against plain ones.
  - **Read.** The step adds the message's own access to `observed` and the message's view to
    `pending`. It does not `learn` the message's view.
  - **Write.** The new message's view is `released me`, plus the write's own access, plus
    `found.view` when the operation also reads. The last part is C11's release sequence through
    read-modify-writes.
- **Fences.**
  - `acquire` joins `pending me` into `views me`.
  - `release` sets `released me` to `views me`.
  - `acquire_release` does both, acquiring first.
  - `seq_cst` does `acquire_release`, then today's `after_fence`.
- **Unchanged.** The `acquire_release` and `seq_cst` steps stay as they are, except that a read
  also adds its message's access to `observed`. Accesses keep execution-order numbers, so `Weak`
  still has no load buffering (`the_machine_has_no_reads_from_cycle`).

### Logic

Core's formulas are read at one thread view (`fseen`, `fat`; `logic/ownership`). `Weak` reads
them at the triple (`views`, `released`, `pending`). It adds two modalities, following iRC11
(Dang, Jourdan, Kaiser and Dreyer, POPL 2020):

- `frel P` holds when P holds at the thread's `released` view.
- `facq P` holds when P holds at the thread's view after its next acquire fence.

The rules:

- `release_fence` takes P to `frel P`, and a duplicable P to `P ⋆ frel P`.
- `acquire_fence` takes `facq P` to P.
- `relaxed_row` gains a `relaxed_released` case: a relaxed write may keep a non-`pure` invariant
  I if the writer gives `frel (I new)`. A relaxed read of such a message gets `facq (I old)`.

Its existing `pure` cases are unchanged.

### Theorems

1. **`Weak` contains today's machine.** A program with no relaxed step and only `seq_cst` fences
   has the same runs. Every proof made today carries over.
2. **The `acquire_release` step simulates the relaxed one, up to faults.** Take a run of today's
   machine in which a relaxed call takes an `acquire_release` step. `Weak` matches each of its
   steps, or faults first. Matched states keep `views`, `observed`, `released`, `pending`, message
   views and `fenced` pointwise no larger. The faults can't be dropped. When T0 writes `data`
   plainly and then relaxed-stores `x`, and T1 relaxed-loads `x` and then reads `data`, today's
   step makes T1 learn T0's view, while `Weak` reports a race, as C11 does. The proof needs each
   `assume` (`message_at_age`, `skips_nothing_fenced`, `insert_message`) to be anti-monotone in the
   views. x86-64's lowering (plain `mov` for relaxed operations) inherits its proof through
   theorem 3, because a proved program never faults in `Weak`.
3. **Adequacy over `Weak`.** Each row in core's atomic spec, `relaxed_row` and the two fence rules
   included, is sound for `Weak`'s step, and the existing adequacy theorem holds over `Weak`.
4. **Mapping, AArch64.** Every execution that `aarch64.cat` allows for mir-llvm's output under the
   table below is a run of `Weak`.

| Relaxed | LLVM | AArch64 |
|---|---|---|
| load | `acquire` | `ldapr` |
| store | `monotonic` | `str` |
| `swap`, `fetch_add` | `acquire` | `swpa`, `ldadda` |
| fence acquire / release / acq_rel / seq_cst | `fence` | `dmb ishld` / `dmb ish` / `dmb ish` / `dmb ish` |

The proof does not replay just any linear extension of `po ∪ rf`. The global views (`fenced`,
which `after_fence` and the `SeqCst` steps join and publish, and `woken`) synchronise outside
C11's `hb`. Take T0 doing `str x=1; dmb ish` and T1 doing `dmb ish; ldapr x`, which reads 0.
`aarch64.cat` allows it, yet in the order T0-then-T1 T1's fence learns T0's write. So the order
extends `po ∪ rf ∪ ob|SC`, where `ob|SC` is `ob` restricted to `SeqCst` fences, `SeqCst` accesses,
waits and wakes. Two facts are proved:

- `po ∪ rf ∪ ob|SC` is acyclic, from `ob`'s acyclicity;
- an `ob` path from F0 to F1 makes T1's later reads see what T0 published, because
  `W →bob F0 →ob F1 →bob R →fre W` is a cycle.

At each read the replay shows that `join views observed` does not pass over the read message. That
follows from `hb ; eco` irreflexivity, with `hb` built from:

- acquire/release `sw`;
- C11 fence synchronisation (`[F_rel]; po; rf; po; [F_acq]`);
- release sequences through read-modify-writes;
- `woken`;
- the `fenced` edges above.

Each new `ob` fact gets a litmus test in `proofs/litmus/`:

- message passing through `dmb ish` and `dmb ishld`, with `str` and `ldapr` around them;
- a release sequence through another thread's `ldadda`;
- CoRR with `ldapr`;
- the R shape above;
- `str x; dmb ish` against `ldar y; ldapr x`;
- a relaxed read passed on by a release write (the `rfe; bob; rfe; bob; fre` cycle).

### Ripple

In fork `rattle-lemmas` the change reaches:

- **50 `.antt` files** that cite `perform_atomic` or `after_fence`: the backend's refinement lemmas
  under `compiler/backend/codegen/*/refinement` and `compiler/backend/passes/*/theory`, the
  `Synchronizing` lemmas, and `bootstrap/proof`. Theorem 1 keeps their statements. Their proofs
  gain a case for each new step.
- **46 files** that use `fseen` or `fat`, which see formulas read at the triple of views.
- **159 `.antt` and `.rt` files** that match on `acquire_release` or `seq_cst`, which the new
  `Ordering` constructor and `FenceKind` reach across the language, MIR lowering and codegen.
- **`relaxed_load`** in `Atomic.antt`, which hands out `fat W (K old)` for invariants that are not
  `pure`. Its soundness proof is redone with the smaller W.

### Placement: a machine beside today's (amended before implementation)

Built literally, the design above changes `Message`, today's `acquire_release` and `seq_cst`
steps, and `Ordering`. In fork `danger`, 36 of the 51 files that cite `perform_atomic` or
`after_fence`, and the 17 files that build `Message` literals, sit under `compiler/backend`. Fork
principle 1 ([rattle-fork.md](rattle-fork.md)) keeps that tree byte-identical to upstream. So
`Weak` changes no existing definition.

- **A new module.** `logic/semantics/machine/src/Weak.antt` defines `Weak`'s state as today's
  `World` plus `Extra`: `observed`, `released` and `pending` per thread, and each message's
  coherence part, keyed by its access number. In `Weak` the `World`'s `views` are the
  happens-before views, which are smaller than today's.
  - **Its own step.** `Weak` has its own step relation beside `Machine.Step`, because `StepBy` is
    fixed to `World` and `perform` and `ThreadStep.calls` enters every call.
  - **Existing requests.** A request today's machine has runs through `World.perform` unchanged.
    `Weak` adds two things around it:
    - **First, an `assume`.** Before each atomic and each `wait`, `Weak` assumes that no message the
      request passes over (`take age messages`) is in `observed me`. Without it, `perform` checks
      only `views me`, and CoRR is lost.
    - **Then the `Extra` update,** made from the state before the request. `Weak` re-finds the
      message read with `message_at_age` at the same age. That is deterministic, because the age
      indexes one fixed list. It joins that message's coherence part into `observed`, and gives a
      new message the writer's `observed`.
  - **The oldest message.** `messages_at` makes the oldest message up, with `access = 0`, which is
    a real write's number. `Weak` adds nothing to `Extra` for it.
  - **The seq_cst fence.** Core's `fence(SeqCst)` is a `SeqCst` swap on a local `AtomicU32`, not
    the `fence` intrinsic. It moves to its own function, `seq_cst_fence`, which `relaxing` names.
    `Weak` treats a call to it as `acquire_release` followed by `after_fence`, and publishes
    `observed` into a coherence twin of `fenced`. mir-llvm's `FENCE_BY_SWAP` moves to that
    function.
- **Relaxed calls are known by callee.** `Weak` takes `relaxing : FunctionId → Option
  RelaxedCall`, which names core's `relaxed_load`, `relaxed_store`, `relaxed_swap`,
  `relaxed_fetch_*` and `relaxed_compare_exchange`, and `acquire_fence`, `release_fence` and
  `acquire_release_fence`. A call to one of them is a single `Weak` step, the relaxed step or the
  fence above, and its body is not entered.
  - Core's `load`, `store` and the others call these functions for `Ordering::Relaxed`.
  - Their bodies stay the `acquire_release` intrinsics, so Rattle's x86-64 back end compiles them,
    and today's machine runs them, exactly as now.
  - mir-llvm knows only `core::sync::atomic::fence` by path. It does not know `acquire_fence`,
    `release_fence` or `acquire_release_fence`. It already weakens any `relaxed_*` body in an
    unverified build (`relaxed_atomics = !verified`). So before M2 adds `relaxed_store`, mir-llvm
    must emit `fence acquire`, `fence release` and `fence acq_rel` for the three functions.
    Otherwise an unverified AArch64 build emits `str` behind an empty `fence(Release)`. One list
    generates both `relaxing` and mir-llvm's `is_relaxed_atomic`.
  - The `impl-Atomic-$T` functions are monomorphic, so the function id fixes the size. Each
    `relaxed_*` body stays one intrinsic. Calls through function pointers or `dyn` reach the same
    `Callee.id`. mir-llvm decides per instance, so it and `Weak` agree.
- **The theorems, restated.**
  1. With `relaxing = λ _. none`, `Weak`'s runs are today's runs, on the same `World`. The proof
     rests on an invariant that holds while no relaxing call has run: `observed ⊆ views`,
     `released ⊆ views`, and `pending = ∅`.
  2. **Not needed for x86-64.** x86-64 stays proved on today's machine. The logic keeps one syntax
     with two models, and today's model reads `frel` and `facq` as the identity. The new
     `relaxed_released` case is not `by_relaxing`, so its soundness on today's machine is a
     theorem of its own.
  3. **Adequacy over `Weak`.** A program proved with core's rows has `Weak` runs, with `relaxing`
     naming core's functions, that are free of faults and races and end in their postconditions.
     Each `relaxing` function's contract (`relaxed_row`, the fence rules) must hold both for its
     `Weak` step and for its body on today's machine.
  4. Proved in Danger (`WeakReplay.antt`) over a litmus-level `Weak`. Milestone M4 links it to
     Rattle's `Weak.antt`.
- **Milestones.**
  - **M1.** `Weak.antt`'s step and theorem 1, in the machine library, with no existing module
    edited.
  - **M2.** Core's relaxed functions, `seq_cst_fence` and the `Relaxed` dispatch, each with its
    own row, with core's and std's proofs passing under the trusted bootstrap and Bazel. It lands
    after or with mir-llvm's fences for the fence functions.
  - **M3.** `frel` and `facq` in the logic, and adequacy over `Weak` (theorem 3). This ports the
    adequacy proved against `Machine.Step` (about 10 files in `logic/sep/src/Adequate`) to
    `Weak`'s step, and proves the `relaxed_released` case on today's machine.
  - **M4.** A simulation from Rattle's `Weak.antt` to the model in Danger's `WeakReplay.antt`.
  - mir-llvm may lower relaxed stores to plain `str` only after M3.

### Liveness

A Rattle verdict states liveness. `IsCorrect` (`logic/guarantees/src/Guarantee.antt`) has
`terminates` and `threads_return` whenever the claim's `total` is `some`: on every fair run, the
process ends and no thread is left unreturned. Adequacy proves them over today's machine
(`logic/sep/src/Proofs/Adequacy.antt`, `ends_fairly`, `threads_return`, `total_call_returns`), and
x86-64 runs today's machine, so the verdict holds there.

Theorem 3 is safety only: a proved program's `Weak` runs never fault and keep the trace allowed.
Termination and returning threads are unproved under `Weak`. Until they are, a total claim must not
carry over to a lowering that relies on `Weak`, which is mir-llvm's plain `str` for relaxed stores.
So the verdict refuses `total = some` for a program that can call a `relaxing` function. Fork
5b7e041a1 on `wip/weak-adequacy`, written and not yet built, adds the check to the prover's
`check_program` and `check_assuming` (`compiler/proving/prover/src/verdict.rt`):
- It acts only when `main` claims to end: the main crate's theorem records `main`'s
  `may_be_total`, which is what makes `main-guarantee`'s `total` `some`.
- It walks the linked MIR from `main`. A function leads to what its body names. A trait impl is
  reached through its own id or its trait's, so a generic or `dyn` call counts.
- Reaching one of `core_relaxing_ids`' 62 functions refuses the verdict and names the function.
  These are the relaxed loads, stores, swaps, exchanges and `fetch_add`s, and the four fences.
- `relaxing_functions` builds their ids from the same paths. The FNV-1a ids of those paths equal
  the list's numbers.

A partial `main` still gets its verdict. Meanwhile the explorer and Danger's checker refuse weak
orderings that race.

### Settled by review

Two independent reviews settled these points. The second, of the placement, found the
seq_cst fence and mir-llvm fence gaps, the oldest-message collision and the need for a step of
`Weak`'s own, all folded in above. The first, of the design, found:

- **The flaws it found.** Theorem 2 needed "up to faults". Theorem 4 needed the `fenced` and
  `woken` edges in its order. `frel` duplicated resources. The coherence part was never published.
  `wait` ignored `observed`.
- **Checked by reasoning over `aarch64.cat`, not yet by herd7:**
  - message passing through fences;
  - the release sequence through `ldadda`;
  - CoRR (a read takes a prefix of the messages, so marking the message it read is enough);
  - SB with `stlr` then `ldapr`;
  - `is_update` with relaxed read-modify-writes;
  - a relaxed read followed by a plain read counting as a race.

A relaxed read adds the message's access to `observed`, not to `views`, so the race checks stay
C11's.

### (a) progress

Theorem 4 is proved for the table above, up to a plain race. No counterexample to the design
turned up.

- **The step.** `proofs/src/Weak.antt` runs `Weak`'s step on litmus programs. It covers:
  - the relaxed, `acquire_release` and `SeqCst` reads and writes;
  - `fetch_add` with `found.view` and `is_update`;
  - the four fence kinds and `fenced`;
  - `observed`, `released` and `pending`, each with a coherence part;
  - the race check of plain accesses.

  It searches every interleaving and every age. It matches herd7 on the design's tests:
  - `MP+dmb.ish+dmb.ishld-ldaprs`, Never; Weak reaches exactly herd7's three states;
  - `RS+dmb.ish+ldadda+dmb.ishld`, Never, and `RS+po+ldadda+dmb.ishld`, Sometimes;
  - `CoRR+ldaprs`, Never;
  - `W+dmb.ish+dmb.ish-ldapr` and `W+dmb.ish+ldar-ldapr`, Sometimes;
  - `MP+dmb.ish+ldar-ldapr`, Never;
  - `WRC+ldapr-stlr+ldaprs` and `WRC+ldapr-dmb.ish+dmb.ishld-ldaprs`, Never;
  - `SB+dmb.ishs`, Never, and `SB+dmb.ishld-ldaprs` and `SB+stlr+ldaprs`, Sometimes;
  - `2RMW+ldaddas`, `LB+ldaprs`, `MP+dmb.ishs`, `R+dmb.ishs`, `2+2W+dmb.ishs` and
    `IRIW+dmb.ishs`, Never;
  - `MP2W+po+ldaprs`, which is now allowed.

  A plain load after a relaxed flag races, and fences make it race-free.
- **The replay.** `proofs/src/WeakReplay.antt` proves
  `every_aarch64_execution_replays_on_weak_up_to_a_plain_race`. The execution order extends
  `po`, `rf` into atomic loads, and `ob` between `SeqCst` fences, and it is always acyclic
  (`steps_have_no_cycle`). In that order every step is legal: no load or store passes a write
  in its thread's `views` or `observed`. `Know` builds those views and the messages' two parts
  as `Weak`'s step does, or as a superset. The proof follows `Replay.antt`. Each `Know` fact
  gives an `ob` chain to the step, or a chain through two `SeqCst` fences that the order puts
  backwards.
- **What the proof showed.**
  - A message carries what came before `str` only through a release fence, the store's own
    access, or a read-modify-write's acquiring read, since `str` itself orders nothing.
  - A thread's own store that its next `ldadda` reads reaches other threads only through
    coherence, because `coi` is not in `ob`. So a witness may be a coherence successor of the
    write, and `fr ; co ⊆ fr` closes the case.
  - Wording only: `released` must hold a coherence part as well, as the design's pairs say. The
    line "always a subset of `views`" covers its happens-before part.
- **Still open.**
  - The replay covers the (a) table and plain accesses. Programs that mix in `acquire_release`
    or `SeqCst` accesses, waits or wakes are checked only on litmus tests.
  - `Know` is matched to `Weak.antt`'s step by construction, not by a simulation proof.
  - Theorem 1 needs the 50 files that cite `perform_atomic` or `after_fence` to gain a case for
    each new step.
  - Theorem 2 needs each `assume` to be anti-monotone in the views.
  - Theorem 3 needs `frel` and `facq` over the triple and `relaxed_load`'s soundness proof redone,
    plus the 46 `fseen`/`fat` files and the 159 files that match on `Ordering`.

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
