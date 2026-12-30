# Danger — language design

Danger is a systems language with Rust's static guarantees, Rust's runtime performance, Rattle-class
compile times, and the formal modeling of TLA+ and P built into the language specification itself.

The one-sentence pitch: **the program you ship is the model you checked.** There is no separate TLA+
file that drifts from the code, and no P harness that tests a re-implementation. The concurrency
semantics of every Danger program are defined, in the spec, as a TLA+-style transition system, and
the toolchain can enumerate that transition system directly from the compiled code.

That sentence is a theorem with side conditions, not a slogan. §2 states the theorem, what the type
system must prove for it, and what it does *not* promise; §7 lists what is trusted; every
`danger check` result prints the assumptions it rests on.

## 1. Goals and non-goals

| Goal | Bar |
|---|---|
| Memory and thread safety | Exactly Rust's: ownership, moves, borrows with non-lexical lifetimes (Polonius formulation), lifetimes in signatures, `Send`/`Sync`, exhaustive `match`, no data races in safe code, `unsafe` as the explicit escape hatch. |
| Runtime performance | Rust's. Zero-cost abstractions, no GC, no runtime beyond what Rust's std has. Model and ghost code is erased: a release binary contains no trace of verification. |
| Compile time | Rattle's targets: ~10x faster debug builds than `rustc`, <100 ms edit-to-binary incrementally. Modeling features may never sit on that path (§6.2). |
| Formal modeling | TLA+: state, actions, invariants, action properties, temporal properties (`[]`, `<>`, `~>`), `ENABLED`, weak/strong fairness on named actions, refinement mappings (safety and fairness), history and prophecy variables, symmetry, state constraints. P: event-driven state machines, asynchronous messages with move semantics, `receive`, monitors with hot/cold liveness states, environment and fault models, systematic exploration of the real implementation. |
| Syntax | Rust's, extended. Syntax is not where Danger innovates; every snippet here is illustrative. |

Non-goals: full functional-correctness proofs (Rattle's and Verus's territory; Danger is
complementary — model checking of finite instances, not deductive proof); weak-memory verification of
arbitrary `unsafe` code in v1 (§2.8 gives the roadmap); real-time/hybrid verification.

## 2. The central idea: one step semantics, two executions

### 2.1 Two semantics and the theorem that relates them

Every Danger program has two meanings, defined together in the spec:

1. **Native semantics** — what the optimized binary does on real threads. Identical to Rust.
2. **Step semantics** — a labeled transition system `(Init, Next)` in the sense of TLA+. A *state* is
   the value of every modeled primitive (atomics, locks, channels, mailboxes, wait sets), every live
   task's owned data and program counter, and all ghost state. A *step* is one atomic transition by
   one task (or by the environment: a fault, a timer, a crash). States between steps are
   **boundary states**; properties are defined over boundary states only.

`danger check` explores the step semantics. Because the step semantics is *derived from the same
MIR* (including unwind edges) that the native backend compiles, model and code cannot drift.

**Reduction theorem (the spec's central proof obligation).** Let `P` satisfy obligations O1–O9 of
§2.2. For every native execution `σ` of `P` there is a behavior `τ` of the step semantics such that:

* **T1 (per-task equivalence).** Each task performs in `τ` the same operations with the same results
  as in `σ`, except for the task's *in-flight step* at the end of a finite `σ`: its pre-commit
  operations are undone and its post-commit operations are completed.
* **T2 (failures).** Every assertion failure and panic in `σ` occurs in `τ`.
* **T3 (invariants).** If invariant `I` holds in every boundary state, then every native state
  satisfies `I` *after undoing pre-commit and completing post-commit in-flight steps*. Native
  intermediate states that no task can observe are not claimed to satisfy `I` (§2.5).
* **T4 (deadlock).** `σ` ends with all live tasks blocked iff `τ` ends in a deadlock state.
* **T5 (liveness).** If `σ` is infinite and fair, `τ` is a fair behavior with the same sequence of
  *visible* events (§2.5), so every stutter-invariant temporal property over the property footprint
  that holds of all fair step behaviors holds of `σ`.

This is Lipton's reduction (Lipton, CACM 1975) in the form used for atomicity type systems (Flanagan
& Qadeer, PLDI 2003), extended to liveness as in Cohen & Lamport, "Reduction in TLA" (CONCUR 1998).
T3–T5 are where a naive reading of Lipton goes wrong, and each depends on a specific rule below:
T4 on blocking-first (§2.3), T5 on step termination and visibility, T3 on its "modulo in-flight"
qualifier. The theorem is to be mechanized against a λRust-style core (RustBelt: Jung et al., POPL
2018); until it is, it is the largest item in the trusted base (§7).

### 2.2 What must be proved for the theorem to hold

| # | Obligation | Discharged by |
|---|---|---|
| O1 | **Data-race freedom of plain accesses**: two accesses to one location by different tasks, at least one a write, are never adjacent in any interleaving, unless both are operations of a modeled primitive. | Borrow checker + `Send`/`Sync`. This is exactly RustBelt's adequacy theorem, and it is *literally* the statement that every plain access is a both-mover. |
| O2 | **Primitive contracts**: every modeled primitive operation is linearizable to the atomic specification the mover table (§2.4) assumes, and the table's commutation claims hold of those specifications. | Trusted per primitive (std is `unsafe` inside), then checked: `danger check --movers` verifies each commutation claim against the primitive's spec machine on bounded instances. |
| O3 | **Step shape** `R? N? L*` (§2.3). | The model runtime, mechanically. |
| O4 | **Blocking-first**: an operation that can block is the first visible operation of its step. | The model runtime. |
| O5 | **Step termination**: every step terminates; in particular post-commit code neither blocks nor diverges. | Left movers are non-blocking by table; divergence is caught by a fuel bound and reported as an error — never silently pruned. |
| O6 | **Visibility**: an operation whose effect a checked property, monitor, refinement mapping or shared ghost variable can observe is a non-mover for that check (§2.5). | Computed by `danger check` from property footprints. |
| O7 | **Ghost non-interference and totality** (§3.3): ghost code cannot influence, block, prune or diverge real execution. | Type system (flow typing) + checker (ghost failure is an error, never a prune). |
| O8 | **SC applicability**: every atomic access outside verified primitives is `SeqCst`, or is abstracted soundly (§2.8). | Checker refuses otherwise. |
| O9 | **Symbolic identity**: heap addresses, task ids and hash seeds are not observable except through equality. | Model builds make them symbolic; an ordering or arithmetic use is reported. |

The payoff of building modeling into a language with a borrow checker is O1: *the borrow checker is
the soundness argument for the model's atomicity.* In C/C++/Go/Java any field access might be shared,
so a model of the code must either split at every memory access or trust the modeler. But O1 is one
obligation of nine. The original claim that the borrow checker alone makes the reduction sound was
too strong: mover-ness of the *synchronization* operations is a property of their specifications,
not of the type system, and several of them are movers only conditionally.

### 2.3 Where steps begin

Every operation is classified **B** (both-mover, invisible), **R** (right-mover), **L** (left-mover)
or **N** (non-mover). All R operations in the table block; all L operations never block.

A step is `R? N? L*` with B operations anywhere. Precisely, a boundary is placed immediately before
a visible (non-B) operation `o` iff:

* (a) `o` can block and a visible operation has already occurred in this step (**blocking-first**); or
* (b) `o` is R or N and an N or L has already occurred in this step; or
* (c) the boundary is forced: a `label`, a crash point (§3.8), or `--atomicity=fine`.

Why (a), which classic `R* N? L*` lacks. Tasks `A: lock a; lock b` and `B: lock b; lock a` deadlock
natively. If `lock a; lock b` were one step it would be enabled only when both locks are free and
would take both at once: the deadlock state is unreachable in the model. Reduction with several
blocking right-movers in one step preserves safety but not deadlock or liveness, and enabledness of a
task (needed for fairness and `ENABLED`) would be ill-defined. With (a), a task is enabled iff the
first visible operation of its next step is enabled, and every natively blocked task sits at a
boundary. A critical section `lock; …; unlock` with no nested blocking is still one step. Nested
acquisitions cost one step each; a later optimization may re-merge them when a declared lock order
proves acyclicity.

Boundaries are a decision of the **model runtime**, not of code generation: model builds yield at
every modeled operation and the explorer continues the current step when the rule allows. This keeps
compilation function-local (§6.2), lets mover classes depend on whole-program facts and on the
properties being checked, and makes `--atomicity=fine` (a boundary before every visible operation,
loom's granularity) a flag. `fine` exists to cross-validate the reduction: on any model, `fine` and
`reduced` must agree on every verdict, and the toolchain's own test suite checks that they do.

`label name;` forces a boundary and names the program point so properties can mention it
(`worker[i].at(cs)`), like PlusCal labels — but optional.

### 2.4 The mover table

Mover-ness is a pairwise commutation property, so one extra operation on a primitive can destroy it
for the others. The table is therefore **conditional**. A *class* is a primitive's static type
(optionally refined by allocation site); conditions are evaluated by `danger check` over the whole
program, never by `danger build`. A state-dependent condition must be stable under other tasks'
actions.

| Operation | Class | Condition; otherwise N |
|---|---|---|
| Local computation; owned data; data behind `&mut`; thread-confined interior mutability (`Cell`, `RefCell`, `Rc`: `!Sync`, so confined by O1, including inside a held `Mutex`) | B | — |
| Read through `&T` of memory outside any `UnsafeCell` | B | O1. The mutation that follows a shared borrow is always separated from the last read by a synchronizing operation (join, scope end, reference count), so no conflicting access is adjacent. |
| Access through a held lock guard | B | — |
| Allocation, deallocation | B | Addresses symbolic (O9). |
| `choose` | B | All alternatives are explored; a step is a relation. |
| `Mutex::lock`, `RwLock::read`, `RwLock::write` | R | No `try_*`/timeout/`is_locked` on the class. A failed `try_lock` commutes with neither a neighbor's `lock` nor its `unlock`. |
| Guard drop (unlock) | L | Same condition. |
| `try_lock`, lock with timeout | N | Opt-in abstraction: model failure as spurious (may fail even when free); then the class keeps R/L. Sound for safety, too weak for liveness. |
| `Condvar::wait` | N then R | Two operations: *release-and-enqueue* (N, since `notify` needs no lock), a boundary, then *wake-and-relock* (R). Wait sets are explicit state so lost wakeups are real deadlocks; spurious wakeups are a model option. |
| `notify_one`, `notify_all` | N | `notify_one` picks the waiter nondeterministically. |
| Atomic load/store/RMW/CAS | N | B while the object is reachable from one task only (dynamic). Atomics inside a held lock are still N. |
| `send` to a `pairwise` or `bag` mailbox (§3.5), or on a channel whose only sender this task holds | L | Unbounded, and no `try_recv`/`len`/timeout on the class. |
| `send` to a `fifo` mailbox or channel with several senders | N | Two sends to one FIFO queue do not commute: arrival order is state. |
| `send` on a bounded or rendezvous channel | N, blocking | A full queue makes `recv` and `send` non-commuting. |
| `recv`/dequeue by the sole consumer of an unbounded queue; unbiased `select` | R | Biased `select`, MPMC receive, bounded channels: N. |
| `try_recv`, `len`, `is_empty`, `recv_timeout` | N | Their presence demotes `send` and sender drop on the class. |
| Last-sender drop (disconnect) | L | As `send`. Receiver drop: N. |
| `spawn` | L | Task ids symbolic (O9). |
| `join`, scope end | R | — |
| Task termination | L | N if `is_finished` is used on the class. |
| `Arc::clone` | B | No count observers (`strong_count`, `get_mut`, `try_unwrap`, `into_inner`, `make_mut`, `Weak::upgrade`) on the class. |
| `Arc` drop | B | No count observers **and** the payload is drop-inert (its drop glue reaches no visible operation). Otherwise which task runs the destructor is observable. |
| `OnceLock`/`LazyLock` | N to initialize or to observe "uninitialized"; B once initialized (stable). |
| `park`/`unpark`, `Barrier`, timers, clock reads, `extern` calls | N | — |
| Thread-local access | B on a plain thread | On an executor task the location is per worker and the worker running each resumption is chosen nondeterministically. |
| Operation carrying an anchored shared-ghost block or observed by a monitor (§3.3, §3.5) | N | §2.5. |

The correction with the widest reach: **`send` is not a left mover in general.** Handlers
`A: send q,a1; send q,a2` and `B: send q,b` can natively produce `[a1,b,a2]`, which no interleaving
of atomic handlers produces; the same failure occurs with single sends to two mailboxes in opposite
orders. Handler atomicity ("macro-steps") is sound exactly for actor semantics in which delivery
order between different senders is not fixed at send time (Agha, Mason, Smith & Talcott, JFP 1997),
which is why P and Coyote, whose mailbox is a single FIFO queue, schedule at every `send`. §3.5
makes the ordering guarantee part of the mailbox's type so the checker can use the strongest sound
class.

### 2.5 What properties observe

Boundary states are the only states a property sees. Reduction preserves what *tasks* can observe;
a property is an extra observer with more power than any task (it reads every primitive at once), so
it must be accounted for the way partial-order reduction accounts for visible transitions (Peled,
CAV 1994).

* The **footprint** of a check is every primitive, label and ghost variable read by its invariants,
  temporal properties, refinement mapping and monitors.
* **Visibility rule (O6).** An R or L operation that writes the footprint is demoted to N for that
  check. Each step then changes the footprint through at most one operation, and the sequence of
  footprint values at boundaries equals, modulo stuttering, the native sequence.
* Owned and lock-protected data is observed **as of boundaries**. Updates made by B operations inside
  one step are seen together, which is what makes `a + b == 100` under one mutex checkable at all.
  A boundary inside a critical section (a nested lock, an atomic after a send) exposes the partial
  update, exactly as a PlusCal label would.
* Consequence for users: an invariant relating two primitives updated in one step
  (`x.store(1); send(q, m)` and `[](x == 1 => !q.is_empty())`) is checked with the two updates as
  separate steps, and fails, as it does natively.

### 2.6 Things that are not operations

* **Panics and unwinding.** A panic is control flow along MIR unwind edges; each cleanup action
  (guard drop = unlock and poison, sender drop, `Arc` drop) is classified by the table like any other
  operation. Lock poisoning is lock-protected state. An uncaught panic ends the task and is a
  property violation unless the task is declared `may_panic`; `panic = abort` is a terminal state.
* **`async`/`await`.** An `await` is not a boundary. Awaiting a leaf future *is* that primitive's
  operation (async `recv`, async `lock`, timer); awaiting anything else is a call. Dropping a
  suspended future (cancellation, `select!`) runs its destructors at the suspension point, which is
  always a boundary. The executor is abstracted to a nondeterministic scheduler, which is sound for
  safety. For liveness that abstraction assumes preemption; `model { executor: cooperative(k) }`
  models `k` workers that a task holds between suspensions, and the checker flags any cycle of steps
  with no suspension in an executor task.
* **Allocator, addresses, ids, hash seeds (O9).** Allocation returns a fresh symbolic address; states
  are fingerprinted after heap canonicalization, so two states differing only in addresses are one
  state (Iosif, heap symmetry, 2002). Pointer-to-integer casts, `ThreadId` formatting and
  `HashMap` iteration order are environment nondeterminism: by default the model fixes a
  deterministic order and reports every program point where such a value reaches a branch or a
  message; `model { hash_order: nondet }` explores orders.
* **Thread-locals** — see table. Destructors run in the thread's final step.

### 2.7 `unsafe` code and primitive contracts

`unsafe` that keeps a type sequential (`Vec`, `String`, intrusive lists behind `&mut`) needs no
contract: it must be memory-safe and semantically well-typed in RustBelt's sense, and is then a
both-mover by O1. A contract is required exactly where `unsafe` *introduces sharing*:
`unsafe impl Sync`/`Send`, `UnsafeCell` inside a `Sync` type, `static mut`, FFI.

A footprint annotation is not enough to model such a type. The contract is a **reference model**:
`#[model(spec = path)]` names a safe Danger implementation over modeled primitives, with a mover
class per operation. Model builds substitute the reference model (as loom and Shuttle substitute
`std::sync`). Two layers of checking follow, in the style of layered refinement (Kragl & Qadeer,
"Layered concurrent programs", CAV 2018; Armada, PLDI 2020):

* **Layer 0**: `danger check --impl` runs the real `unsafe` implementation at `fine` granularity
  under the stateless engine and the weak-memory model (§2.8), and checks linearizability against its
  reference model (Herlihy & Wing, TOPLAS 1990).
* **Layer 1**: applications are checked with primitives replaced by their atomic specifications,
  under the reduction theorem.

`extern` functions are N operations whose results are havoc within their types, or follow a declared
`spec fn` stub. A usable ecosystem needs modeled `fs`, sockets and clocks in the standard library.

### 2.8 Memory model

**v1: sequential consistency, enforced, not assumed.** SC is exactly right for programs whose shared
state goes through locks, channels and `SeqCst` atomics: data-race freedom gives SC for the first two
(Boehm & Adve, PLDI 2008), and RC11 gives SC when every atomic access is `SeqCst` (Lahav et al.,
"Repairing sequential consistency in C/C++11", PLDI 2017). It is **unsound** for safe code that uses
`Relaxed`/`Acquire`/`Release`, which Rust permits without `unsafe`; store-buffering alone breaks
Dekker-style code that an SC checker passes. Therefore:

* A reachable non-`SeqCst` access outside a verified primitive makes `danger check` fail, unless
* the location is declared `#[model(havoc)]`: every load of it returns an arbitrary value of its type
  (or declared range) and every CAS may fail. This over-approximates RC11 behaviors of that location
  and is the intended treatment of statistics counters. (That the remaining `SeqCst` accesses stay SC
  is a proof obligation, see `docs/archive/design-review.md`.)
* `#[model(assume_sc)]` overrides the refusal and is printed in every result as an unsound
  assumption.

Std's own primitives use weak orderings internally; they are trusted to implement their SC
specifications (as proved for `Arc` in RustBelt Relaxed: Dang et al., POPL 2020).

**Roadmap.**

1. *Robustness checking.* Decide, during SC exploration, whether every RC11 behavior of the program
   is an SC behavior (Lahav & Margalit, "Robustness against release/acquire semantics", PLDI 2019;
   Margalit & Lahav, POPL 2021). A robust program keeps the reduction theorem, the stateful engine
   and liveness checking unchanged. This covers most release/acquire code and is the highest-value
   step.
2. *RC11 exploration for non-robust code*, in the stateless engine only, with execution-graph DPOR
   as in GenMC (Kokologiannakis, Raad & Vafeiadis, PLDI 2019) and CDSChecker (Norris & Demsky,
   OOPSLA 2013), which is also loom's model. This is the engine for Layer 0 (§2.7). The model is RC11,
   not the promising semantics (Kang et al., POPL 2017): RC11 forbids load-buffering cycles that C11
   nominally allows and no mainstream compiler produces; the spec says so.
3. *Liveness under weak memory* only with a fairness notion defined for it (Lahav et al., "Making
   weak memory models fair", OOPSLA 2021). Until then liveness results require SC or robustness.

The mover table is an SC table. Under RC11 a non-`SeqCst` access is not a simple non-mover, so
steps 2–3 run at `fine` granularity; reduction under TSO needs an ownership discipline (Cohen &
Schirmer, ITP 2010) and is not planned.

## 3. Language layers

### 3.1 Danger core (Rust)

Rust's surface language: items, traits, generics, closures, pattern matching, modules, `async`, and
`unsafe`. Borrow checking follows Polonius (Matsakis, 2018), in its location-sensitive form and run
lazily: the cheaper NLL analysis first, Polonius only for functions NLL rejects. Differences from
Rust, all in service of compile time (§6): no turing-complete procedural macros at build time
(declarative macros plus pre-compiled, sandboxed, cached WASM macros); trait coherence is checked per
crate with no global fallbacks; and generic code is compiled polymorphically in debug builds (§6.1).

### 3.2 The math sublanguage (TLA+ values)

`spec` items and `ghost` code may use mathematical values that cannot exist at runtime: unbounded
`Int`, `Set<T>`, `Map<K,V>`, `Seq<T>`, records, tuples, set comprehensions,
`forall x in S: P`, `exists`, and TLA+'s `CHOOSE`. These are *value* types (immutable, structurally
compared, no ownership, no destructors) — TLA+'s universe, typed. They are erased in native builds.

* Math types are a separate kind: they cannot instantiate a real generic parameter, have no layout
  (`size_of::<Int>()` is an error), and real types enter the math world only through `snap` (§3.3).
* `CHOOSE x in S: P` is TLA+'s *deterministic* choice (the same value for the same `S` and `P`). It
  is unrelated to `choose` (§3.8), which branches the state space.
* The sublanguage stays first-order with bounded quantification and local, bidirectional type
  inference, so that type checking is linear (§6.2) and a symbolic back end remains possible (§4.2).

### 3.3 Ghost state

`ghost` variables, fields, parameters and statements exist only in the step semantics. They relate
implementation state to abstract state: history variables, prophecy variables (§3.4), and
linearization-point annotations.

**Erasure laws.** These are language rules, and they are also what keeps ghost code off the build's
critical path (§6.2).

* **E1 — No ghost-to-real flow**, explicit or implicit: no real assignment, branch, loop bound, panic
  or termination may depend on a ghost value. Ghost code must terminate and may not `assume`; a
  ghost panic or fuel exhaustion in `danger check` is an error, never a pruned path. Otherwise ghost
  code could remove real behaviors from the model, which is the unsoundness Abadi & Lamport's
  conditions on auxiliary variables exist to prevent ("The existence of refinement mappings", 1991).
* **E2 — Erasure commutes with checking.** Type inference, trait selection, borrow checking, layout
  and ABI of real code are computed with ghost code removed. Ghost code is then checked against
  those results and can add no constraint to them. A ghost field is zero-sized; a ghost parameter is
  absent from the ABI and from function-pointer types.
* **E3 — Ghost code reads real state by snapshot.** `snap(place)` yields the math-typed view of a
  real value (`T: Model`, derived structurally; containers view as `Seq`/`Set`/`Map`). A snapshot is
  an instantaneous shared read and holds no borrow, so ghost code can never make real code fail to
  borrow-check. Ghost code may not move, drop or mutably borrow real values.

**Ownership of ghost state.** Ghost data obeys the same ownership discipline as real data, and that
is what makes it compatible with reduction:

* *Owned ghost* — ghost locals, ghost fields of owned or lock-protected data — is governed by the
  borrow checker like real data and its updates are both-movers by O1.
* *Shared ghost* — ghost statics, i.e. TLA+ history variables written by several tasks — may be
  written only by a ghost block **anchored** to one real operation:
  `x.compare_exchange(a, b) with ghost |r| { if r.is_ok() { log.push(b) } }`. The block runs
  atomically with that operation, sees its result, and makes it a non-mover (§2.5). This is the
  Owicki–Gries rule for auxiliary variables and the shape Iris and Verus give to linearization
  points. Anchoring makes ghost semantics independent of where the checker happens to place
  boundaries.
* Properties, invariants and refinement mappings are not code in a task: they read the entire
  boundary state, including inside locks and mailboxes, and borrow nothing.

### 3.4 Prophecy variables

Needed when a linearization point or an abstract choice depends on the future (Herlihy–Wing queue;
any refinement that needs a backward simulation).

* `let p = prophecy::<T>(domain)` creates a one-shot prophecy over a finite `domain`. In the step
  semantics creation branches over the domain. `p.value()` is a math value, freely copied.
* The prophecy is an **affine ghost token**; `resolve(p, v)`, anchored to a real operation, consumes
  it. Ownership therefore enforces at-most-once resolution, the same exclusive-token discipline as
  Iris prophecies (Jung et al., "The future is ours", POPL 2020) and the `&mut` final-value
  prophecies of RustHornBelt (Matsushita et al., PLDI 2022).
* A branch whose guess differs from the resolved value is **infeasible** and is discarded at the
  resolve. It is not a deadlock and not a terminal state.
* **Soundness rule.** A violation is reported only in a state that is not *doomed*, where a state is
  doomed if every maximal path from it reaches a failed resolve. Without this rule a wrong guess
  yields spurious refinement failures before it is discarded. A prophecy that is never resolved is
  unconstrained, so all its branches are feasible and the property must hold for all of them. Every
  real behavior survives on at least one branch (the one that guesses what will be resolved), so no
  real violation is lost.
* Prophecies are erased by E1–E3 like any ghost state. Sequence prophecies and prophecy under
  liveness are open (see the review).

### 3.5 Machines (P)

```danger
machine Acceptor {
    var promised: Ballot = Ballot::ZERO;
    var accepted: Option<(Ballot, Value)> = None;

    start state Serving {
        on Prepare { b, from } => {
            if b > self.promised { self.promised = b; send from, Promise { b, accepted: self.accepted }; }
        }
        on Accept { b, v, from } => { ... }
        defer Shutdown;
    }
}
```

Machines have P's constructs: `entry`/`exit` handlers, `goto`, `raise`, `defer`, `ignore`, `halt`,
dynamic creation, and `send`, which **moves** the payload: ownership transfer is how Danger rules out
shared mutable state across messages, so the step semantics never models aliasing between machines.
An event with no handler, `defer` or `ignore` in the current state is an error, as in P. A machine
compiles natively to a task on a work-stealing executor with an MPSC mailbox; it costs the same as
hand-written async-actor code.

**Mailbox ordering is part of the machine's type**, because it decides whether a handler is atomic
(§2.4):

| Discipline | Guarantee | `send` | Handler |
|---|---|---|---|
| `pairwise` (default) | FIFO per sender–receiver pair; no order between senders. What Erlang, Akka and one TCP connection per peer give, and the only FIFO guarantee that survives distribution. | L | One step: dequeue, local work, all sends. |
| `fifo` | One total arrival order. P's semantics; exact for the in-process MPSC queue. | N | Dequeue through the first `send` is one step; each later `send` starts a step. |
| `bag` | No order. Models a reordering network. | L | One step. |

The native mailbox is the same MPSC queue in all three cases. `pairwise` and `bag` are sound
over-approximations of it: every native behavior is a model behavior, and a counterexample that
relies on cross-sender reordering is a real bug once the machines are on different nodes. A machine
that relies on total arrival order in-process declares `fifo` and pays for it in states; dynamic
partial-order reduction recovers most of the cost when sends target different mailboxes.

Other P features:

* **`receive { case E => … }`** inside a handler blocks until a listed event is in the mailbox,
  leaving the others queued. It is a blocking dequeue, so it begins a new step.
* **Bounds.** Mailboxes are unbounded in the semantics. `bound(E, k) assert` makes more than `k`
  queued `E` an error; `bound(E, k) assume` truncates the search and is reported (§3.9). A natively
  bounded mailbox with back-pressure is a different primitive whose `send` blocks (N).
* **Monitors** (`spec machine`) are ghost machines that observe events. An observation is an anchored
  ghost effect, so an observed operation is a non-mover: `observes send E` sees the global order of
  sends, as in P, and splits handlers at each observed send; `observes deliver E` sees dequeues and
  costs nothing, since the dequeue already begins the step. Monitors are erased from release builds
  and can be compiled into test builds as runtime checks.
* **Hot and cold states.** A behavior violates a monitor iff from some point on the monitor is only
  in `hot` states — including a finite behavior that ends or quiesces while hot — under the declared
  fairness (§3.7). In randomized testing, where no cycle is detected, the same condition is
  approximated by a step threshold and reported as a *potential* violation, as in Coyote.

### 3.6 Tasks and shared memory (TLA+/PlusCal)

Plain threads and tasks over `Atomic*`, `Mutex<T>`, `RwLock<T>`, `Condvar`, channels and `Arc` are
modeled primitives: each has a specification machine in the standard library spec, with the mover
classes of §2.4. A thread body compiles natively to ordinary code; in a model build it compiles to a
resumable state machine (the same lowering as `async`) that yields at every modeled operation, so its
locals and program counter become part of the TLA+ state.

Lock acquisition order among waiters is nondeterministic in the model. Fair locks are separate types
(`FairMutex`) whose specification carries the fairness (§3.7).

### 3.7 Properties

```danger
invariant agreement { chosen.len() <= 1 }                    // []P over boundary states
step_invariant monotone |old, new| new.ballot >= old.ballot; // [][A]_v
property progress: forall i in 0..N: worker[i].at(want) ~> worker[i].at(cs);
property drains: always eventually queue.is_empty();
property live: always (enabled(worker[0].acquire) => eventually worker[0].at(cs));
refines Consensus via |s| s.ghost_chosen;                     // TLA+ refinement mapping
fairness weak(worker[i]);                 // WF on every step of the task
fairness strong(worker[i].acquire);       // SF on one named action
fairness strong(net.deliver);             // SF on one alternative of a choose
```

* `invariant` — state predicate over every reachable boundary state (§2.5 for what that means
  natively). `assert` in code is an invariant at a program point and transfers exactly (T2).
* `step_invariant` — a predicate over each step's pre- and post-state: TLA+'s `[][A]_v`.
* `property` — stutter-invariant LTL (no next-time operator) over state predicates, `at(label)` and
  `enabled(action)`, checked under the declared fairness.
* **Actions and fairness.** An *action* is a named set of steps: a task, a label, a handler
  (`machine.on(Event)`), or a named alternative of a `choose`. `weak` and `strong` apply to actions,
  as `WF_v(A)` and `SF_v(A)` do; per-task fairness is the special case and is too coarse for lossy
  channels and lock acquisition. There is **no default fairness**: a liveness property with no
  fairness declaration is checked against all behaviors, and results print the fairness assumed.
  Fairness may be declared only on program and environment actions, which keeps specifications
  machine-closed (Abadi & Lamport). Every fairness declaration is an assumption about the native
  scheduler or environment: weak fairness of a thread is what an OS scheduler provides; strong
  fairness of a `Mutex` acquisition is *not* provided by an unfair lock, and the checker says so
  unless the lock type's specification grants it.
* **`enabled(A)`** — TLA+'s `ENABLED`. Well-defined because of blocking-first (§2.3).
* **Deadlock, termination, quiescence** are distinct. *Terminated*: every task finished; treated as
  infinite stuttering. *Quiescent*: every remaining task is a machine waiting on an empty mailbox;
  legal, and stuttering, unless a monitor is hot. *Deadlock*: no step enabled and some task is
  blocked on anything else; always an error unless disabled.
* **`refines S via f`** — `S` is a `spec` (an abstract module: variables, `Init`, `Next`, fairness;
  generic over constants, instantiated like TLA+'s `INSTANCE`). `f` is a pure function of the
  boundary state. The checker verifies `Init => S.Init(f(s))`, and for every step `s -> s'` either
  `S.Next(f(s), f(s'))` or `f(s) = f(s')`. Operations that write `f`'s footprint are non-movers
  (§2.5); an implementation step that must map to two abstract steps is split with a `label`.
  `S`'s fairness conjuncts become temporal obligations on the implementation, evaluated with
  `enabled` on the abstract actions, so refinement covers liveness as in TLA+. Linearizability is
  refinement to the atomic specification with anchored ghost linearization points (and prophecy
  where needed).
* **Compositional use.** Once `C refines S` is checked, a model of `C`'s clients may substitute `S`
  for `C` (`model … { use S for C }`), in the manner of P's module system (Desai et al., OOPSLA
  2018). This is the scaling mechanism; whole-system explicit-state checking does not scale.

### 3.8 Environment, faults and time

* **`choose lo..hi`, `choose any of S`, `choose { name => …, name => … }`** are nondeterministic in
  the step semantics, with finite branching. Natively they are resolved by an environment source the
  program supplies (randomness, input, a fault injector). Named alternatives are actions, so they
  can carry fairness (`strong(net.deliver)`).
* **Fault models** are library code built on `choose`: lossy, duplicating and reordering links,
  partitions.
* **Nodes.** A `node` groups machines and tasks into one address space and one failure domain.
  Messages between nodes travel on `link`s with a declared network model, and their payloads must be
  `Wire` (owned, serializable, no borrows or shared pointers): a move across a link is a copy onto
  the wire. Natively each node can be built as its own binary, with a transport that must refine the
  link model — TCP with reconnection is pairwise FIFO with loss of a suffix and possible duplication
  on retry, not a reliable FIFO.
* **Crash and recovery.** `crash` is an environment action on a node. Fields declared `durable`
  survive; everything else, including the node's mailboxes, resets to its initial state. `Durable<T>`
  has `write` and `sync`: a crash keeps a nondeterministic prefix of unsynced writes (weaker file
  system models are selectable; cf. Pillai et al., OSDI 2014). Reduction is **not** sound across a
  crash, because a step whose in-flight part will never be completed cannot be "completed" as T1
  requires. Hence **crash points**: on a crashable node there is a boundary before every operation
  whose effect escapes the node (a send on a link, a durable write, a sync). A crash before a step's
  first escaping effect is equivalent to a crash at the preceding boundary, since everything else is
  volatile.
* **Timers and time.** `Timer` is a primitive: natively a real timer; in the step semantics it may
  fire at any step after it is armed, and `cancel` returns whether it won the race with firing (the
  fired event may already be queued). That is P's time-abstract model. Protocols whose correctness
  depends on durations (leases) use the explicit-time library: a `now` variable advanced by a `tick`
  action, with bounds on clock skew as model constants (Lamport, "Real time is really simple", 2005).
* **`extern`** — see §2.7.

### 3.9 Model configurations

```danger
model small for Paxos {
    const N_ACCEPTORS = 3;  const N_PROPOSERS = 2;  const MAX_BALLOT = 3;
    symmetric AcceptorId;
    constraint max_ballot_seen <= MAX_BALLOT;
    view |s| s.without(history_log);
    check agreement, progress;
}
```

TLC's `.cfg` lives in the source.

* **Constants.** Only `model const` parameters can be overridden. In model builds they are runtime
  values and cannot appear in types or const generics, so a model shares compiled code with every
  other model (§6.2). `assume` constrains them, as TLA+'s `ASSUME`.
* **Symmetry.** `symmetric T` requires `T` to be a *scalarset* (Ip & Dill, 1996): the type system
  permits only equality on it — no ordering, arithmetic, hashing to an order, or indexing of
  non-symmetric arrays — so the reduction is sound by construction rather than by the user's promise
  as in TLC. Symmetry is applied to safety checks only (§4.1).
* **`constraint`** (TLC's CONSTRAINT / ACTION-CONSTRAINT) and `bound … assume` truncate the search.
  They make every result *bounded*, and can hide liveness violations; results say so. A constraint
  reads what an invariant reads, and never a mailbox or a lock's owner: sends and unlocks change
  those as left movers, so a constraint on them would prune the two atomicity modes differently
  (`proofs/src/Stuttering.antt`, `constraints_agree` and `a_constraint_that_sees_a_mover_prunes_one_mode`).
* **`view`** — the state abstraction used for fingerprints (TLC's VIEW), typically to drop
  history variables.
* `danger check` refuses unbounded types in reachable state unless the model bounds them.

## 4. Toolchain

| Command | What |
|---|---|
| `danger build` | Compile the erased program to native code. Ghost and spec code is checked on a separate lane that never delays the binary (§6.2). Never runs the model checker. |
| `danger check [model]` | Model build plus exploration. Separate command, because state-space exploration is unbounded work. `--atomicity=fine`, `--movers`, `--impl`, `--inductive` select the modes described in §2 and §4.1. |
| `danger test --pct` | Randomized systematic testing (PCT: Burckhardt et al., ASPLOS 2010; random walk) for state spaces too big to exhaust. |
| `danger replay trace.json` | Re-execute a counterexample deterministically against the real native binary, under a controlled scheduler, in a debugger. |
| `danger conform trace.log` | Trace validation: check that a log of visible events from a production or test run is a behavior of the step semantics or of a `spec` (Cirstea et al., 2024; P's PObserve). The check for deployments the model cannot enclose: separate binaries, real networks, trusted `unsafe`. |
| `danger check --attest` / `danger build --require-checked` | Record that model `M` passed at semantic hash `H` of the checked items; let a release build demand a current attestation. A hash lookup, not a check. This is what makes "the program you ship is the model you checked" enforceable. |
| `danger export --tla` | Emit the step semantics of a model as TLA+, for cross-checking with TLC or Apalache. |

### 4.1 The checker

Two engines over one model runtime:

* **Stateful** (TLC-style): explicit states, fingerprint set, BFS for shortest counterexamples.
  States are hashable because model builds reify every task as a value (§3.6) and canonicalize the
  heap (§2.6). Required for liveness, refinement and prophecy.
* **Stateless** (loom/Shuttle/Coyote-style): re-executes from the start under a controlled
  scheduler, with dynamic partial-order reduction (Flanagan & Godefroid, POPL 2005; Abdulla et al.,
  POPL 2014) or PCT. It needs no state capture, so it also drives the *native* binary with scheduler
  hooks, which is how programs with FFI or trusted `unsafe` are tested, and it is the weak-memory
  engine (§2.8).

Reductions, and the combinations that are sound:

| Reduction | Safety | Liveness |
|---|---|---|
| Lipton step merging (§2.3) | yes | yes, given O4–O6 |
| Symmetry (§3.9) | yes | off; fair-cycle detection on a quotient graph needs Emerson & Sistla's construction (TOPLAS 1997) |
| Partial-order reduction | yes | only with the cycle proviso (Peled, 1994); off by default |
| `constraint`, bounds | bounded result | bounded result, may hide violations |

* **Liveness**: the property's negation as a Büchi automaton, product with the state graph, SCC
  search. Weak fairness is decided per SCC (each weakly fair action is taken or disabled somewhere in
  it). Strong fairness needs the recursive decomposition for Streett conditions: drop the states
  where an untaken strongly fair action is enabled, and recurse.
* **Refinement**: per-edge check of the mapping; fairness obligations as liveness.
* **Inductive invariants**: `--inductive Inv` checks `Init => Inv` and `Inv ∧ Next => Inv'` from all
  states satisfying `Inv` within the bounds, the first step beyond reachable-state checking.
* **Counterexamples** in source terms: per step, the task, action, source span and a diff of changed
  variables; the lasso of a liveness violation is marked; environment choices are recorded so
  `replay` is deterministic.
* **Every result prints its assumptions**: bounds and constraints, fairness, symmetry, memory-model
  abstractions, trusted contracts reached, fingerprint collision probability.
* **Parallel**: workers share a lock-free fingerprint set; disk-backed for large spaces.

### 4.2 Beyond explicit state

Explicit-state checking of real code tops out at small configurations. The step semantics is
specified as a transition relation independent of the engine so that symbolic engines (bounded model
checking, k-induction, IC3 over an SMT encoding, as Apalache does for TLA+) can be added; §3.2's
restrictions on the math sublanguage exist for that. Not in v1.

## 5. How this differs from what exists

| | Danger | Rust + loom | TLA+ | P / Coyote | Verus/Rattle |
|---|---|---|---|---|---|
| Model = shipped code | yes | yes | no | P: no (models, plus log conformance); Coyote: yes | yes |
| Shared memory + messages in one model | yes | shared only | yes (hand-written) | messages only | yes |
| Liveness under fairness | yes, per action | no | yes | monitors; heuristic in testing | limited |
| Refinement to abstract spec | yes | no | yes | module-level | via proofs |
| Atomicity | derived: type system + checked mover table | splits at every atomic | chosen by the modeler | scheduling point at each send | n/a |
| Weak memory | refused or abstracted in v1; RC11 on roadmap | yes (C11 subset) | no | no | n/a |
| Rust-grade memory safety | yes | yes | n/a | no | yes |

## 6. Compile-time architecture

Rattle's published targets are 10x faster debug builds than Rust and under 100 ms edit-to-binary.
Danger takes the same route, and adds one rule: verification never touches the build's critical
path.

### 6.1 The fast path

1. **Data-oriented compiler** (Zig/Carbon style): arena-allocated, struct-of-arrays IR, interned
   identifiers, no pointer-chasing ASTs. Lexing, parsing and item collection are embarrassingly
   parallel per file.
2. **Polymorphic generics in debug** (Swift style): a generic function is compiled once and takes
   witness tables; no monomorphization in debug builds. This removes rustc's dominant debug-build
   cost. Functions whose layout depends on a generic constant are instantiated on demand. Release
   builds specialize, guided by profile.
3. **Function-granularity incremental queries** with signature firewalls: editing a body re-checks
   and re-codegens only that body, unless its signature changes. Borrow checking is per function and
   cached by content hash.
4. **Fast debug backend** (copy-and-patch/Cranelift-class) plus an **incremental linker** that patches
   per-function sections in place. Release uses an optimizing backend (LLVM-class).
5. **No build-time arbitrary code**: no `build.rs`; macros are declarative or sandboxed WASM with
   cached expansions.

### 6.2 The modeling firewall

The modeling features threaten the fast path in six specific ways. Each has a rule; the rules are
part of the language definition, because a compiler cannot retrofit them.

| Threat | Rule |
|---|---|
| Ghost code participating in type inference, trait selection or borrow checking of real code, so that a ghost edit re-checks or changes real code. | **Two lanes** (E2, E3). The *binary lane* parses, erases ghost and spec syntactically (ghost blocks are skipped by delimiter matching), then checks and compiles real code. The *spec lane* checks ghost and spec code against the binary lane's cached results, in parallel, and reports diagnostics without gating the link in the edit loop. A batch `danger build` fails if either lane fails. |
| Properties that name function internals (`worker[i].at(cs)`, locals), creating property→body dependencies that defeat the signature firewall. | A function's **model interface** — its labels, named actions and the task-level variables it exposes — is a separate query with its own hash. Properties may reference only model interfaces. A body edit that leaves the interface unchanged invalidates no property. |
| Whole-program facts: conditional mover classes (§2.4), property footprints (§2.5), drop-inertness. | Never computed by `danger build`. Model codegen yields at every modeled operation and is function-local; classes and boundaries are data the model runtime consults (§2.3). A model build is therefore as incremental as a native one. |
| Model constants that change types (`[T; N]`), forcing a recompile of the world per model. | `model const` values are runtime values in model builds and cannot appear in types (§3.9). |
| A second lowering of every function (resumable state machine) and of std. | Model artifacts are a separate cache, built only by `danger check`/`danger test`, never by `danger build`. Spec-only traits (`Model`) have witnesses only there. |
| Pressure to run "just a small check" during builds. | No construct can invoke the checker at build time. `--require-checked` is a hash lookup (§4). |

Spec-lane type checking must itself stay linear: the math sublanguage has no refinement or dependent
types and no solver (§3.2). The compiler's own benchmark suite asserts the firewall: building a crate
with its spec and ghost code present must cost within noise of building it with them stripped.

## 7. Trusted base and reported assumptions

The compiler and checker *enforce* O3–O9 of §2.2. What remains trusted:

1. The reduction theorem itself, until mechanized (§2.1).
2. Primitive contracts and `unsafe` reference models (O2, §2.7), to the extent `--movers` and
   `--impl` have not checked them.
3. Both lowerings of MIR: the native backend and the model lowering. `replay` and `conform` exist to
   test this link empirically.
4. The memory-model stance (§2.8) for any `assume_sc`.
5. Environment models: `extern` stubs, link models, durable-storage models, timers, and every
   fairness declaration, which is an assumption about a scheduler or network (§3.7).
6. Model bounds: a pass is a pass for that configuration.

## 8. Prototype in this repository

The repository contains `dangerc`, a working prototype of the modeling half of Danger. It follows the
architecture above, with one shortcut: it has **no native backend of its own**. Executable code
lowers to Rust, so `rustc` provides the borrow checker, type checker and optimizer. The real
guarantees therefore hold for prototype programs, and the prototype demonstrates the
semantics without claiming Danger's compile speed. Per program it emits two Rust lowerings:

* **native**: each process becomes a plain Rust function on an OS thread, with atomics as `std`
  atomics, mutexes as real locks and mailboxes as real queues. Ghost code is erased. This is
  hand-written-Rust performance.
* **model**: each process becomes a resumable state machine (program counter plus hoisted locals),
  with steps placed by a conservative instance of the §2.3 rule: every atomic operation, `lock`,
  `recv` and `label` begins a step, and local code, ghost code, left-moving sends and unlocks join
  the step in progress, giving `(R | N) L*`. Blocking-first holds by construction. A generic explorer
  (`danger-rt`) runs it with BFS, invariants, deadlock detection, assertion and panic capture,
  `leads_to` liveness under declared fairness, refinement checking, and source-level counterexample
  traces.

The prototype covers a subset: SC atomics, mutexes, mailboxes, `choose`, ghost state, invariants,
`leads_to` and refinement. Where it implements a feature, §2–§3 are normative for it. Where it
diverges, the divergence is deliberate and reported:

* Mailboxes default to the `pairwise` discipline (per-sender FIFO), so a `send` is a left mover;
  `unordered` mailboxes are `bag`s. There is no exact `fifo` discipline yet.
* Fairness is not declared per action (§3.7). Every process is weakly fair unless marked `unfair`,
  receiving from each sender is strongly fair, and each run prints the assumption. Liveness
  checking is Streett-style SCC decomposition over the explored graph.
* Predicates cannot read mailboxes, which satisfies the visibility rule (§2.5) by exclusion.
  Anchoring shared ghost writes (§3.3) is not enforced yet.
* `--fine` atomicity defers every send and unlock to its own transition, taken by the same
  process before its next step. That is exactly the semantics in which they are not folded into
  the preceding step. `scripts/verify.sh` requires both modes to give the same verdict on every
  example variant, which is the prototype's empirical check that its step placement is sound.

See `PROTOTYPE.md` for the prototype's syntax and `examples/` for programs where the checker
finds bugs that are very hard to find any other way. `docs/archive/design-review.md` records the review that
produced the rules above and the open questions.
