# The host as emitted code: cells, bound waits, task lifetimes, proved progress

`danger locks --header --guards` made a model's locks the C++ locks (docs/host.md, "The locks as C++ types"). This
design does the same for the rest of a host's concurrency: the atomics and flags that carry protocol state, the
condition variables and their predicates, the background tasks and jobs and what they capture, and the order of a
lifecycle. The model stays the one description; `danger host FILE.dg --header OUT.h` writes the C++ types, and a
hand-written C++ file can change that state only through them. Then the claims `danger check` and `danger prove` settle
for the model hold of the C++ that runs, not of a description beside it.

Four parts, each a piece of sugar over the forms Danger has (so the explorer, `audit`, `test` and the prover read them
unchanged), plus what the prover needs to settle the claims they bring:

1. **`cell`**: a host component's shared state and the only transitions that change it.
2. **Bound waits**: a `cell guarded by M` owns its condition variable, the predicates waited for and the notifies.
3. **Task lifetimes**: `anchor`, `captures` and `release`, with a claim and an emitted check that no task or job
   outlives what it captures.
4. **Progress**: liveness proved for every length of run in host models, with measures a model can give, and bounded
   bypass (`overtakes .. at most Y`) as a safety claim.

## 1. Cells

```
#[host(class = "StorageSharedMergeTree", name = "drop_state")]
cell drop_state {
    var replica_left: bool = false;
    var tombed: bool = false;
    transition leave() { replica_left = true; }
    transition rejoin() when replica_left && !tombed { replica_left = false; }
    transition tomb() when !tombed { tombed = true; }
    transition load_tomb(t: bool) { tombed = t; }
}
```

- A `var` is `bool` or an unsigned integer (`u8` .. `u64`). Its initial value is a literal or a param.
- A `transition NAME(ARGS) [when GUARD] { BODY }` is one atomic step. `GUARD` and the right sides of `BODY` read the
  cell's vars, the arguments, params and literals, with `!`, `&&`, `||`, comparisons, `+`, `-`, `*`, `/`, `%`
  (anything else is refused). `BODY` is assignments `VAR = EXPR;` and `if COND { .. } [else { .. }]`. Every
  right side is read in the state before the step, as in a `spec` action.
- In a proc: `drop_state.tomb();` takes the transition. Its guard false is a failed assertion,
  `drop_state_tomb_refused`, so `danger check` reports the run that would refuse and `danger prove` proves none does.
  `let ok: bool = drop_state.try_tomb();` is the same step when the guard holds and no change when it does not: a
  compare-and-swap, and `ok` says which. A read is `drop_state.tombed`, one atomic load, in a proc or a claim.
- **Lowering.** Each var is `shared __cell_drop_state_tombed: T`, read with `load`. Each transition is a `lock` of a
  leaf mutex of the cell, `__cell_drop_state: Mutex<bool> level 0`, that reads every var, checks the guard, and
  stores the new values, with no interleaving point inside: one step of the explorer, as a spec action is. A read
  outside a transition is one `load`, also one step. So every run of the C++ below is a run of the model.
- A var may be written only by its cell's transitions; a `store` to one, or a read without the cell's name, is
  refused.

### The C++ of a cell

`danger host FILE.dg --header OUT.h` writes, for each cell, `danger::host::cell::NAME<Host>`:

- When the vars fit in 64 bits (a `bool` is a bit, a `uN` is `N` bits), one `std::atomic<std::uint64_t>`. A reader is
  one `load`; a transition is a compare-and-swap loop that reads the word, checks the guard, computes the new word and
  swaps it in. Otherwise the vars are a struct under a `Backing` leaf mutex (`std::mutex`), and reads take it too.
  All accesses are sequentially consistent, as the model's are.
- `bool tombed() const`, one per var; `Snapshot snapshot() const`, every var at once.
- `void tomb()` refuses when the guard is false: `Host::refused(danger::host::Transition::drop_state_tomb)`, which may
  throw (a host makes it a `LOGICAL_ERROR`), and the thread aborts if it returns. Nothing is changed.
  `bool try_tomb()` returns `false` instead.
- No other member changes the state: the storage is private, and the class has no setter, no `operator=` and no
  reference to its word. `DANGER_CELL_drop_state(Host)` declares the member the `#[host]` attribute names.
- `danger::host::Transition` and `danger::host::Cell` name every transition and cell, and `transition_names` the
  strings a trace writes.

A hand-written store to a cell's state does not compile: that is the plant.

## 2. Bound waits

A cell can live under a lock of the model instead of in an atomic word, and then it owns the condition variable that
waits for it:

```
#[host(class = "StorageSharedMergeTree", name = "sync_state")]
cell sync_state guarded by state_mutex {
    var sync_generation: u64 = 0;
    transition synced() notifies all { sync_generation = sync_generation + 1; }
    wait progressed(seen: u64) until sync_generation != seen;
}
```

- `guarded by M` names a scalar leveled mutex of the model. A transition or a wait of the cell is legal only in a
  `lock .. = M { .. }` block, which the compiler checks as it checks every lock.
- `notifies all` (or `notifies one`) is part of the transition: its step changes the vars and notifies the cell's
  condition variable. A transition can't change the vars and forget the notify.
- `wait NAME(ARGS) until PRED [for D];` declares a predicate the cell waits for. In a proc,
  `sync_state.wait_progressed(seen);` or `let woke: bool = sync_state.wait_progressed(seen) for D;` is the `wait`
  statement of host.md on the cell's condition variable with `PRED` as its condition, so the lost-wakeup verdict,
  backstops and spurious wakeups apply unchanged. `PRED` may also read a var of an atomic cell (`watch.generation`).
- **C++.** `danger::host::cell::sync_state<Host, Mutex>` holds the vars, a `std::condition_variable_any` and nothing
  else. Each transition and wait is `DANGER_TSA_REQUIRES(mutex)`, so Clang's `-Wthread-safety` refuses a call without
  the model's lock at compile time, and it checks at run time, through `danger::locks::Held`, that the lock the thread
  holds is that one. `wait_progressed(lock, seen)` and `wait_progressed_until(lock, deadline, seen)` call the condition
  variable with the model's predicate, emitted from `PRED`; the caller writes no predicate.

## 3. Task and job lifetimes

A job must never outlive what it captures. The model says what each captures and when each captured thing goes away:

```
anchor parts;                                   // something tasks and jobs use: the partitions' state
task merge_task on merge_pool captures parts { .. }
job fetch(x: u64) on fetch_pool captures parts { .. }
proc shutdown { deactivate merge_task; join fetch_pool; release parts; }
```

- `anchor NAME;` declares a resource. `release NAME;` is the moment it is destroyed: after it, nothing may use it.
- `captures A, B` on a `task` or `job` says the body uses them.
- For each task `T` that captures `A`, the compiler adds `invariant T_within_A: !A.released() || (!T.active() &&
  !T.running())`, and for each job `J` on `POOL`, `invariant J_within_A: !A.released() || (POOL.queued() == 0 &&
  POOL.busy() == 0)`. `A.released()` reads in claims. So "no task outlives what it captures" is checked on every
  schedule and proved like any invariant.
- **C++.** `danger::host::Anchor<A, Host>` is a member declared with the resource. `danger::host::Task<T, Host,
  Holder>` wraps a task holder (the ClickHouse `BackgroundSchedulePoolTaskHolder`): `activate`,
  `activate_and_schedule`, `schedule`, `schedule_after`, `deactivate`. While it is active it counts as a user of each
  anchor it captures. `danger::host::Job<J, Host>` is a token a job's closure captures by value; it counts as a user
  until the closure is destroyed. An anchor destroyed, or `release`d, while any user remains calls
  `Host::outlived(Anchor, user)` and aborts: the check fires at the first destruction in the wrong order, on every
  run, not only when a race lands. A task wrapper destroyed while active does too.

## 4. Progress, for every length of run

The host model's liveness claims (shutdown completes, a DROP ends within its deadline, a watch wakes its waiter) are
explored over the model's values only. What the prover needs for them:

- **Attempt them, and say why not.** A program with a proc that may panic has no liveness proof today, and the prover
  says nothing. A liveness claim is proved given that no assertion fails (the safety claims prove that), and one it
  does not attempt is listed in `unproved` with the reason.
- **Measures a model can give.** `property P: A leads_to B decreases E1, E2;`: `E1, E2` is a lexicographic measure
  (unsigned integers over the state), to be checked as the inferred ones are (no step raises it while `B` is due,
  and some fair helper lowers it), and tried before the inferred ones.
- **Bounded bypass.** `property bg_yields: insert.at(wants_lane) overtaken by merge_task.at(enter) at most 1 until
  insert.at(got_lane);` counts the steps into `merge_task.at(enter)` while `insert` waits, and is the invariant that
  the count never passes `1`: a safety claim, proved by induction. Throughput claims use it ("background work takes
  a lane from a waiting statement at most Y times").
- **Within ticks.** `P leads_to Q within K ticks` is proved as `P leads_to Q` plus a count of ticks (host.md).

## What is checked where

| Property | Model | C++ |
|---|---|---|
| Only the model's transitions change a cell | The vars are written only by its transitions | Private storage: a hand-written store does not compile |
| A transition's guard holds when it is taken | `NAME_T_refused` is an assertion, checked and proved | `Host::refused` (`LOGICAL_ERROR`), then abort |
| A guarded cell is used under its lock | The compiler checks the `lock` block | `-Wthread-safety` at compile time; `Held` at run time |
| A wait's predicate is the model's | The wait statement is the cell's | The predicate is emitted; the caller passes none |
| A change notifies | `notifies` is part of the transition | The emitted transition notifies |
| No task or job outlives what it captures | `T_within_A` invariants | `Anchor` refuses a destruction with users left |
| Shutdown, DROP and watches make progress | Liveness proved for every length of run | Follows from the above: the C++ is the model's transitions |

## Limits

- A cell's transitions are straight-line code over its own vars: no loops, no effects, no other cell's vars. A
  protocol that needs two cells to change together gets one cell.
- The emitted predicate of a wait reads only the cell's vars, its arguments and atomic cells. Data that a lock
  protects but no cell holds stays hand-written, and so does the predicate that reads it.
- Timestamps and counters kept for display (`last_synced_at`, a metric) are not protocol state and stay hand-written.
- The task wrapper checks lifetimes at activation and destruction. It can't see a hand-written lambda that captures
  by reference something that no anchor names; the lint and TSan stay for those.
