# Design review of DESIGN.md

A critical review of the Danger design: what was wrong or missing, what DESIGN.md now says instead,
what the prototype must do differently (tagged **PROTOTYPE-IMPACT**), and what is still open.

Section numbers refer to the revised DESIGN.md. The prototype observations come from reading
`crates/dangerc/src/{ast,model,sema,gen}.rs` and `crates/danger-rt/src/{check,net,oracle}.rs`;
nothing was run.

## 1. Problems found, ranked

### 1.1 `send` is not a left mover; handler atomicity was unsound (soundness, high)

The original table classed `send` as a left mover and concluded "each handler is one step". Two
sends by different tasks to one FIFO queue do not commute: the arrival order is state.

* `A: send q,a1; send q,a2` and `B: send q,b`. Natively `q = [a1,b,a2]` is reachable. With atomic
  handlers it is not.
* It fails with one send per step too. `A: store x=1; send c,a` and `B: store y=1; send c,b`.
  Natively: `x=1`, `y=1`, `send b`, `send a`. An observer can see `x==1 && y==0` and later `c`
  receives `b` before `a`. In the merged model `x==1 && y==0` implies `a` was queued first.

Macro-step semantics is a theorem for actors whose delivery order across senders is not fixed at
send time (Agha, Mason, Smith & Talcott 1997). P and Coyote, with one FIFO queue per machine, put a
scheduling point at every `send` for exactly this reason. Fix: mailbox ordering became part of the
machine's type (§3.5): `pairwise` (default; per-sender FIFO; `send` is L; a sound over-approximation
of the native MPSC queue and the only FIFO guarantee that survives distribution), `fifo` (exact, P's
semantics; `send` is N), `bag` (`send` is L). Bounded sends are blocking non-movers.

### 1.2 `R* N? L*` hides deadlocks and makes enabledness ill-defined (soundness, high)

`A: lock a; lock b` against `B: lock b; lock a` deadlocks natively. As one step, `lock a; lock b` is
enabled only when both are free and takes both; the model has no deadlock. Reduction with several
blocking right movers in a step preserves safety only. It also leaves "task enabled" undefined,
which fairness and `ENABLED` need. Fix: **blocking-first** (§2.3, O4): a blocking operation is the
first visible operation of its step. The step shape is `R? N? L*`.

### 1.3 The mover table ignored observers (soundness, high)

Mover-ness is pairwise. A failed `try_lock` commutes with neither a neighbor's `lock` nor its
`unlock`, so one `try_lock` anywhere makes `lock`/`unlock` on that class non-movers. Same for
`try_recv`/`len`/timeouts against `send`, `strong_count`/`get_mut`/`try_unwrap`/`Weak::upgrade`
against `Arc` clone and drop, `is_finished` against termination. Fix: the table is conditional
(§2.4), conditions are whole-program facts evaluated by `danger check`, and `danger check --movers`
validates every commutation claim against the primitive's specification on bounded instances (O2).

Other primitives the original did not classify, now in the table:

* **Condvar**: `wait` is two operations (release-and-enqueue: N; wake-and-relock: R); wait sets are
  state so lost wakeups appear as deadlocks; `notify` is N.
* **RwLock**: read/write acquire R, release L, same observer condition.
* **Arc drop**: not a mover in general, because *which task runs the destructor* is observable when
  the payload's drop glue does anything visible. Both-mover only for drop-inert payloads.
* **OnceLock/LazyLock**: state-dependent (N until initialized, B after; the condition is stable).
* **Interior mutability inside a Mutex**: `Cell`/`RefCell` are `!Sync`, hence confined; both-movers.
  Atomics inside a held lock remain N.
* **`&T` reads**: both-movers, justified by O1: a later mutation is always separated from the last
  shared read by a synchronizing operation.
* **Allocator, addresses, task ids, hash order**: both-mover only if unobservable; made symbolic
  (O9), with heap canonicalization for fingerprints.
* **Thread-locals**: confined on threads; on executor tasks they are per-worker state shared
  between tasks, modeled with a nondeterministic worker per resumption.
* **async**: `await` is not a boundary; cancellation happens at suspension points, which are
  boundaries; cooperative executors need an explicit model for liveness.
* **Panics**: control flow on MIR unwind edges; cleanup operations are classified individually.

### 1.4 Properties, monitors and ghost code are observers the reduction did not account for (soundness, high)

Reduction preserves what tasks can observe. A property reads every primitive at once, so a step that
changes two footprint elements (`x.store(1); send(q,m)`) shows the property a transition no native
observer-with-a-snapshot would see. Shared ghost variables written by several tasks are shared state
with no mover classification at all, and their meaning depended on where the compiler happened to
put boundaries. Fix: the visibility rule (§2.5, O6) — any R or L operation that writes a check's
footprint is N for that check; shared ghost writes and monitor observations must be **anchored** to
one real operation, which becomes N (§3.3, §3.5). Invariants are stated to hold "modulo in-flight
steps" (T3), which is what Lipton's theorem actually gives.

### 1.5 The theorem was stated too strongly (soundness of the claim, high)

"Every execution of a program free of `unsafe`" excludes every real program, since std is `unsafe`
inside, and "the borrow checker is the soundness argument" covers one obligation of nine. §2.1 now
states five conclusions (T1–T5) and §2.2 nine obligations (O1–O9), with who discharges each. §2.7
replaces the `#[step(footprint)]` annotation, which cannot model a concurrent type, with reference
models and two layers of checking.

### 1.6 Crash injection breaks reduction (soundness, medium-high)

A crash between a step's commit and its remaining left movers is a real behavior that an atomic step
hides (durable write, crash, acknowledgement never sent). The reduction argument "completes" in-flight
post-commit code, which a crash forbids. Fix: crash points before every effect that escapes a
crashable node (§3.8), plus a defined durable-storage model.

### 1.7 Weak memory: silent SC is unsound for *safe* code (soundness, medium-high)

Safe Rust permits `Relaxed`; an SC checker passes Dekker-style code that fails on every real machine.
"Atomics default to SeqCst" does not help when the API takes an `Ordering`. The original text also
described loom/CDSChecker as promising-semantics; they implement a C11/RC11-style model. Fix (§2.8):
v1 *enforces* SC applicability — a non-`SeqCst` access fails the check unless the location is
havoc-abstracted or the user writes a reported `assume_sc`. Roadmap: robustness checking first
(keeps everything else unchanged), RC11 exploration in the stateless engine second, liveness under
weak memory last. The SC stance is acceptable for v1 on those terms and not otherwise.

### 1.8 Prophecy variables were named but not defined (soundness, medium)

Guess-and-discard prophecy in an explicit-state checker reports spurious violations on wrong-guess
branches before they are discarded, and a discarded branch must not look like a deadlock. §3.4
defines one-shot prophecies as affine ghost tokens (ownership gives at-most-once resolution), the
doomed-state rule for reporting, and the argument that no real behavior is lost.

### 1.9 Ghost code versus ownership and erasure was under-specified (soundness + compile time, medium)

"No ghost → real flow" is necessary but not sufficient. Also needed: ghost code must be total (no
divergence, no `assume`), or it removes real behaviors from the model; ghost code must not constrain
real type inference or borrow checking, or erasing it changes what compiles; ghost reads of real
data must not hold borrows. Fix: erasure laws E1–E3 and the owned/shared ghost split (§3.3).

### 1.10 Fairness was too coarse and had no stated default (expressiveness + soundness of liveness, medium)

Per-task fairness cannot express a lossy channel that eventually delivers, or progress through a
contended lock. Fairness is now on named actions, including alternatives of a `choose`; there is no
default; every declaration is flagged as an assumption about a scheduler or network (an unfair
`Mutex` does not grant strong fairness). Strong fairness needs Streett-style SCC decomposition, not
the per-SCC test that suffices for weak fairness (§4.1).

### 1.11 Reductions were listed without their interactions (soundness of liveness, medium)

Symmetry with liveness and partial-order reduction without the cycle proviso are both unsound for
liveness; DPOR belongs to stateless search, not to BFS with a fingerprint set. §4.1 has a table of
which reductions apply to which checks, and splits the checker into a stateful and a stateless
engine. `symmetric` now requires a scalarset type enforced by the type system.

### 1.12 Compile-time threats from modeling (credibility, medium)

Six concrete leaks onto the <100 ms path, each with a rule in §6.2: ghost code feeding inference or
borrow checking; properties naming function internals; whole-program mover and footprint facts;
model constants in types; the second lowering; build-time checking. The key architectural decision
is that **boundaries are chosen by the model runtime, not by codegen** (§2.3), so model builds stay
function-local.

### 1.13 Missing TLA+ and P features (expressiveness)

Added: action properties (`step_invariant`), `enabled`, action-level weak/strong fairness, refinement
of fairness, generic `spec` modules, `ASSUME`, state/action constraints with honest "bounded"
reporting, `view`, inductive-invariant mode, TLA+ export; P's `receive`, unhandled-event errors,
`halt`, mailbox bounds (`assert`/`assume`), send- versus deliver-observing monitors, a precise
hot-state rule, deadlock/quiescence/termination distinction; nodes, links and `Wire` payloads for
separate binaries; crash-recovery with durable state; timers and explicit time; trace validation
(`danger conform`); compositional substitution of a checked spec for its implementation.

### 1.14 Three-year risks

* **"The program you ship is the model you checked" was unenforced.** Added attestations bound to a
  semantic hash and `--require-checked`.
* **Explicit-state checking of real code tops out early.** Mitigations: compositional substitution,
  stateless engine, a transition-relation definition that admits symbolic engines (§4.2).
* **Trust is invisible.** Every result now prints its assumptions; §7 lists the trusted base.
* **Ecosystem.** Different coherence and macro rules mean no direct reuse of crates.io; FFI is havoc
  unless modeled. See open questions.

## 2. What changed in DESIGN.md

* §2 rewritten: theorem with five conclusions, nine obligations, step rule `R? N? L*` with
  blocking-first, conditional mover table, visibility, non-operations (panic, async, allocator,
  TLS), `unsafe` reference models and layering, memory-model stance and roadmap.
* §3.3–3.4 new: erasure laws, ghost ownership, anchoring, prophecy.
* §3.5: mailbox disciplines, `receive`, bounds, monitors, hot/cold rule.
* §3.7: action properties, `enabled`, action fairness, deadlock/quiescence, refinement including
  fairness, compositional use.
* §3.8: named `choose` alternatives, nodes/links, crash-recovery, timers and time.
* §3.9: `model const`, scalarset symmetry, constraints, view.
* §4: two engines, reduction-compatibility table, `conform`, attestations, TLA+ export, symbolic
  roadmap.
* §5: corrected the P column; added atomicity and weak-memory rows.
* §6 split into the fast path and the modeling firewall.
* §7 is now the trusted base (the old obligations list moved to §2.2).
* §8 kept, with the prototype's actual step shape and the rules that are normative for it.

## 3. PROTOTYPE-IMPACT

The prototype's current shape, as read from `model.rs`: every atomic operation, `lock`, `recv`,
`recv timeout` and `label` starts a step; local code, `choose`, ghost code, `send` and the unlock at
the end of a `lock` block join the step in progress. That is `(R | N) L*`.

**Already conforming, no change:** blocking-first (every `lock` and `recv` is a boundary); one
non-mover per step; `choose` as a both-mover with all alternatives explored; lock-protected data as
both-movers; fuel exhaustion and panics reported, not pruned; refinement checked per edge with
stuttering and an initial-state check; weak-fairness test per SCC (taken or somewhere disabled),
restricted to the pending region; `daemon` as the quiescence notion; `recv timeout` modeled as a
timeout that may fire spuriously, which keeps `send` a left mover against it.

**PROTOTYPE-IMPACT 1 — `send` to a FIFO mailbox must not be a left mover.** Today `send` is inline
code in the current step and `Net::send` pushes onto one FIFO `Vec` per receiver, so the model
misses native interleavings (§1.1 above; both counterexamples apply). Do one of:

* (preferred) Make the default mailbox `pairwise`: `Net.boxes[to]` becomes one FIFO queue per
  sender; `receive` asks the oracle to pick among the non-empty sender queues and takes that queue's
  head; `has_message` is "any sender queue non-empty"; the fingerprint covers the per-sender
  structure. `send` needs the sender's pid. No change to step placement or to the native lowering.
* Keep an exact `fifo` attribute on a proc, for which every `send` to it is an interleaving point: a
  boundary immediately before the send, unless the step so far contains only the `recv` or `lock`
  that began it and no atomic operation or other send. Since the destination is a runtime value,
  evaluate the destination first and yield conditionally.

`unordered` mailboxes are bags and stay as they are.

**PROTOTYPE-IMPACT 2 — visibility of sends and unlocks to predicates.** Invariants, properties and
refinement mappings can read `mailbox` (`gen.rs` binds `state.net.boxes`) and ghost state. A step
that performs an atomic operation and then a send changes two things a predicate can relate. Either
(a) compute, per check, whether any predicate reads `mailbox` (or a lock owner) and, if so, make
every `send` (or unlock) an interleaving point for that check, or (b) forbid predicates from reading
mailboxes and lock owners directly and require ghost state for it. (a) is the design; (b) is an
acceptable prototype restriction if it is a compile error, not a convention.

**PROTOTYPE-IMPACT 3 — shared ghost writes must be anchored.** Today a `ghost { … }` statement that
assigns a `ghost` global runs wherever it falls in the current step. The semantics should not depend
on inferred boundaries: require a write to a ghost global to follow, in the same block, the
interleaving operation it annotates (atomic operation, `lock`, `recv`, `label`), with no `send`
between them, and reject it elsewhere. Ghost locals stay unrestricted. With the prototype's step
shape the anchoring operation is already the step's only non-left-mover, so no boundary moves.

**PROTOTYPE-IMPACT 4 — ghost totality.** Ghost code must not be able to remove behaviors: a panic or
fuel exhaustion inside ghost code must fail the check (it does today, through the general panic
path — keep it that way and say "in ghost code" in the message), and there must be no `assume`-like
construct usable from ghost code.

**PROTOTYPE-IMPACT 5 — fairness is explicit and per action.** Today `is_fair(pid)` is `!unfair`:
every process is weakly fair by default. The design has no default fairness.

* Minimum: print, with every liveness verdict, which processes were assumed weakly fair.
* Design-conforming: require `fair` on a proc (or a `fairness weak(...)` item) and treat unmarked
  procs as unfair.
* `send lossy` and `recv timeout` are `choose`s. A sender that retries forever with every send
  dropped, or a receiver that always times out with a message waiting, is a weakly fair cycle, so
  `leads_to` over a lossy link cannot pass. Add strong fairness on the *deliver* alternative: record
  on each edge which alternative was taken; a cycle is unfair if delivery was possible on some edge
  of the SCC and never taken within it. Because this is strong fairness, the per-SCC test is not
  enough: remove the states where the untaken alternative is enabled and recurse on the remaining
  SCCs.
* The 64-process bitmask limits `enabled` and `stepped`; fine for the prototype, but action-level
  fairness needs action ids, not pids.

**PROTOTYPE-IMPACT 6 — `--atomicity=fine`.** Add a mode in which every visible operation
begins a step: in prototype terms, every `send` and every unlock in addition to today's boundaries. Run every example in
both modes in the test suite and require identical verdicts for assertions, invariants, deadlock and
refinement. This is the cheapest available evidence that step placement is sound, and it would have
caught impact 1.

**PROTOTYPE-IMPACT 7 — deadlock versus quiescence wording.** Keep `daemon`, but report a
liveness-pending halt and a deadlock as different verdicts, and treat "all non-daemon procs done,
daemons blocked on empty mailboxes" as quiescence (stuttering). A daemon blocked on a `lock` is a
deadlock, not quiescence.

**PROTOTYPE-IMPACT 8 — atomics, lock, unlock, `choose`, refinement: no semantic change.** Optional
optimization only: an atomic operation may join a step that so far contains just the `lock` or
`recv` that began it (`R N L*`). Do not add it before impact 6 exists to check it. For refinement,
impact 2 applies to the mapping's footprint, and an implementation step that needs two abstract
steps should be split with a `label` rather than by weakening the per-edge check.

**PROTOTYPE-IMPACT 9 (architectural, optional).** The design decides boundaries in the model
runtime: generated code yields before every modeled operation and the explorer continues the step
when the rule allows. The prototype decides statically in `model.rs`. Impacts 1 and 2 already need a
runtime condition (destination discipline, per-check footprint), so moving the `if !__first` test to
a runtime-table lookup is the natural way to implement them.

## 4. Open questions

1. **Default mailbox discipline.** `pairwise` is the default because it gives atomic handlers and is
   what distribution can guarantee, at the price of counterexamples that cannot occur in one
   process. If in-process fidelity to P matters more, the default should be `fifo`. Owner's call.
2. **Mechanizing the reduction theorem.** T1–T5 under O1–O9 are argued, not proved. The conditional
   table makes the proof larger than textbook Lipton. A mechanization over a λRust-like core is the
   single largest piece of trust; until then `fine`-versus-`reduced` agreement and `--movers` are
   the evidence.
3. **Havoc abstraction for non-`SeqCst` locations.** Believed sound under RC11 (the remaining
   `SeqCst` accesses still admit a total order when mixed locations' reads are arbitrary), but this
   needs a proof, particularly for locations accessed with both `SeqCst` and weaker orderings.
4. **RC11 versus what compilers and hardware do.** RC11 forbids load-buffering behaviors that C11
   nominally allows. Choosing it follows GenMC and loom; the spec should state the gap.
5. **Prophecy.** Sequence (multi-resolution) prophecies, and prophecy combined with fairness, where
   Abadi & Lamport's conditions are delicate. v1 is one-shot and safety-only unless this is settled.
6. **Nested locks.** Blocking-first costs a step per nested acquisition. Re-merging under a declared,
   checked lock order looks sound for deadlock but has not been argued for liveness.
7. **Hash-order and address nondeterminism.** The default (fixed order, report where it escapes) can
   miss order-dependent bugs; exploring orders explodes. Is the report enough?
8. **Cooperative executors.** How much of a real executor (work stealing, budgets, `block_in_place`)
   must the `cooperative(k)` model include before liveness verdicts for async code mean anything?
9. **Refinement granularity.** A reduced implementation step that corresponds to two abstract steps
   must be split by hand. Allowing bounded `Next^k` would be more convenient but is no longer TLA+
   refinement step-for-step; is the convenience worth a second notion?
10. **Relationship to Rattle.** Danger and Rattle share the compile-time architecture and a Rust-like
    core. Building Danger's modeling layer on Rattle's front end, rather than a third compiler,
    would also address the ecosystem risk. Not evaluated here; nothing in this review depends on
    Rattle internals beyond the targets quoted in the brief.
11. **Mixed-version models.** Rolling upgrades run two versions of a protocol at once; `Wire` schema
    evolution and checking node A at v1 against node B at v2 are not designed.
12. **Fairness realizability.** Should the checker *refuse* strong fairness on an action whose
    primitive does not grant it, rather than report it?
