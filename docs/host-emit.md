# The host as emitted code: cells, bound waits, stops, task lifetimes, effects, budgets, proved progress

`danger locks --header --guards` made a model's locks the C++ locks (docs/host.md, "The locks as C++ types"). This
design does the same for the rest of a host's concurrency: the atomics and flags that carry protocol state, the
condition variables and their predicates, the background tasks and jobs and what they capture, and the order of a
lifecycle. The model stays the one description; `danger host FILE.dg --header OUT.h` writes the C++ types, and a
hand-written C++ file can change that state only through them. Then the claims `danger check` and `danger prove` settle
for the model hold of the C++ that runs, not of a description beside it.

Six parts, each a piece of sugar over the forms Danger has (so the explorer, `audit`, `test` and the prover read them
unchanged), plus what the prover needs to settle the claims they bring:

1. **`cell`**: a host component's shared state and the only transitions that change it.
2. **Bound waits**: a `cell guarded by M` owns its condition variable, the predicates waited for and the notifies.
3. **Task lifetimes**: `anchor`, `captures` and `release`, with a claim and an emitted check that no task or job
   outlives what it captures.
4. **Progress**: liveness proved for every length of run in host models, with measures a model can give, and bounded
   bypass (`overtakes .. at most Y`) as a safety claim.
5. **Effects**: each declared effect as a C++ call that records its own trace event, and `danger trace check`, which
   refuses a trace event the model does not declare.
6. **Budgets**: a cost claim of the model (`syncs <= views`) over a cell's counters, whose C++ counts through the
   emitted transitions and effects and aborts a debug build at the first count over its bound.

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
  cell's vars, the arguments (`bool` or `uN`), params and literals, with `!` (of a `bool`), `&&`, `||`, comparisons,
  `+`, `-`, `*`, `/`, `%`, and no conversion between widths: anything else is refused. `BODY` is assignments
  `VAR = EXPR;` and `if COND { .. } [else { .. }]`. Every right side is read in the state before the step, as in a
  `spec` action.
- In a proc, task, job or callback: `drop_state.tomb();` takes the transition. A false guard sets a flag of the
  model, and `invariant drop_state_tomb_refused` says it is never set, so `danger check` reports the run that would
  refuse and `danger prove` proves that none does (`tests/fixtures/host_emit/proved.dg`). `let ok: bool =
  drop_state.try_tomb();` is the same step when the guard holds and no change when it does not, and `ok` says which.
  A read is `drop_state.tombed`: one atomic load in code, the state itself in a claim.
- **Lowering.** The vars are packed in 64-bit words as the C++ packs them (a `bool` is a bit, a `uN` is `N` bits, and
  no var straddles two words): `shared __cell_drop_state: u64`, or `[u64; K]`. A transition is a `lock` of the cell's
  leaf mutex `__cell_drop_state_lock: Mutex<bool> level 0` that loads the word, checks the guard and stores the new
  word: writers are serialized, readers load the word once, and the change is the one store, as the C++ change is
  the one compare-and-swap. So every run of the C++ below is a run of the model.
- A var is written only by its cell's transitions: `store`, `=`, `&` of `CELL.VAR` is refused, and the storage has a
  reserved name.

### The C++ of a cell

`danger host FILE.dg --header OUT.h` writes, for each cell, `danger::host::cell::NAME<Host>`:

- When the vars fit in 64 bits, one `std::atomic<std::uint64_t>`. A getter is one `load`; a transition is a
  compare-and-swap loop that decodes the word, checks the guard, computes the new word and swaps it in. Otherwise the
  vars are a struct under a `std::mutex`, and the getters take it too. Every access is sequentially consistent.
- `bool tombed() const`, one per var; `Snapshot snapshot() const`, every var at once.
- `void tomb()` refuses when the guard is false: `Host::refused(danger::host::Transition::drop_state_tomb)`, which may
  throw (a host makes it a `LOGICAL_ERROR`), and the thread aborts if it returns. Nothing is changed.
  `bool try_tomb()` returns `false` instead.
- No other member changes the state: the storage is private, and copy and assignment are deleted.
  `DANGER_CELL_drop_state(Host)` declares the member the `#[host]` attribute names.
- `danger::host::Cell` and `danger::host::Transition` name every cell and transition; `cell_names` and
  `transition_names` (`"drop_state.tomb"`) are the strings a trace writes. A param a cell reads is
  `danger::host::param::NAME`, at the value the model declares.

A hand-written store to a cell's state does not compile: that is the plant.

**Cost** (clang 19 `-O2`, aarch64 Neoverse V2, uncontended, one thread): a transition (`leave()`, a load and a
compare-and-swap through the outlined atomics) takes 7.5 ns, against 5.1 ns for `std::atomic<bool>::exchange` and
0.36 ns for a `store`; a getter takes 0.37 ns, the same as `std::atomic<bool>::load`. A transition is a read-modify-write
that checks its guard, so use one where the protocol changes, not on a hot path that only sets a flag.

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

- `guarded by M` names a scalar mutex of the model. A transition of the cell, a read of its vars and a wait are legal
  only inside a `lock .. = M { .. }` block; a wait is a statement of that block itself, which it releases while it
  waits. Its storage is `shared __cell_sync_state: u64`, changed only under `M`.
- `notifies all` (or `notifies one`) is part of the transition: its step changes the vars and notifies the cell's
  condition variable, `condvar sync_state`. A transition can't change the vars and forget the notify.
- `wait NAME(ARGS) until PRED [for D];` declares a predicate the cell waits for. In a proc,
  `sync_state.wait_progressed(seen);` or `let woke: bool = sync_state.wait_progressed(seen) for D;` is the `wait`
  statement of host.md on the cell's condition variable with `PRED` as its condition, so the lost-wakeup verdict
  (`sync_state_lost_wakeup`), backstops and spurious wakeups apply unchanged. An argument is a local or a literal,
  since the predicate reads it at each wakeup; a `for D` at the call overrides the declaration's. `PRED` may also read
  a var of an atomic cell (`watch.generation`).
- **C++.** `danger::host::cell::sync_state<Host, Mutex>` holds the vars, a `std::condition_variable_any`, and the
  address of its mutex, given to its constructor; `Mutex` is the model's lock from `danger locks --header --guards`
  (a `static_assert` checks which), so the header needs `--locks-include PATH`. Every member takes the mutex the
  caller holds, `Mutex & held`, and is `DANGER_HOST_REQUIRES(held)`, so Clang's `-Wthread-safety` refuses a call
  without the model's lock at compile time (hold it with `danger::locks::Guard`, which Clang sees). At run time it
  checks that `held` is its own mutex and that this thread holds it through `danger::locks::Held`, and else calls
  `Host::unguarded(Cell::sync_state)` and aborts. `wait_progressed(held, seen)` and
  `wait_progressed_until(held, deadline, seen) -> bool` call the condition variable with the model's predicate,
  emitted from `PRED`; the caller writes no predicate. A wait whose predicate reads an atomic cell takes a
  parameter `const watch<Host> & watch_cell` (only that wait). `DANGER_CELL_sync_state(Host, Mutex)` declares the member, bound to the mutex
  member when both are of one class (declare the mutex first).

### Stops, deadlines and the waits of atomic cells

A wait ends when its predicate holds, and also when a *stop* it names is stopped: a query killed while it waits, a
server shutting down. An atomic cell waits too, when its transitions notify:

```
stop killed;                                    // a query's cancellation (one StopSource per query in C++)
stop shutdown;                                  // the server's (one for all)
cell sync_state guarded by state_mutex {
    var generation: u64 = 0;
    transition synced() notifies all { generation = generation + 1; }
    wait progressed(seen: u64) until generation != seen unless killed, shutdown;
}
cell watch {                                    // no mutex: an atomic word with a condition variable
    var fired: u8 = 0;
    transition fire() notifies all { fired = 1; }
    wait changed(seen: u8) until fired != seen unless shutdown;
}
proc query { lock g = state_mutex { let ok: bool = sync_state.wait_progressed(seen); .. } }
proc killer { killed.stop(); }
```

- `stop S;` is a flag that `S.stop();` sets for good; `S.stopped()` reads it in code and claims. `unless S, ..` on a
  wait makes `S.stop()` end it: the call is then `let ok: bool = CELL.wait_W(..) [for D];`, `ok` is the predicate
  as the wait ends (`false`: a stop, or the deadline, ended it), and a call that drops the outcome is refused, so
  the model handles the cancelled case. A call `for D` is the deadline wait of C++'s `wait_until`.
- **Lowering.** `S.stop();` is, for each cell with a wait `unless S`, `lock .. = L { store __stop_S = true; }
  notify_all CELL;`, where `L` is the lock the cell's waits release (its `guarded by` mutex, or an atomic cell's
  leaf lock): so a waiter that checked the flag under `L` is asleep, registered, when the notify comes. The wait's
  condition is `PRED || __stop_S ..`. `S.stop()` under `L` itself is refused (it would wait for itself). An
  atomic cell with a wait or a `notifies` has `condvar CELL`, and a wait is `lock .. = __cell_CELL_lock { wait ..; }`
  (its leaf lock is then level 1, above `__host`, so one may not be held across it under a lock of level 1).
- **The claims they bring.** Each cell with a condition variable has `CELL_lost_wakeup`: no thread sleeps on it for
  ever while its condition, the predicate or a stop it names, holds. So "a stop wakes every waiter that names
  it" and "a transition that notifies wakes its waiters" are the one invariant, checked by `danger check` on every
  schedule and proved by `danger prove` with a lemma of the shape `!(CELL.sleeping(waiter) && stopper.done())`
  (`tests/fixtures/host_emit/stop_proved.dg`, a guarded cell's wait that a kill ends, and `watch_proved.dg`, an
  atomic cell's that a shutdown ends, for every length of run; `deadlock` is proved there too). A wait that two
  things can end (a stop and a notify, or two stops) is checked, not yet proved: the lemma for each is not
  inductive across the other's notify (FEATURE_REQUESTS.md). `CELL.sleeping(P)`, `CELL.timed(P)` and
  `CELL.waiters()` are the condition variable's, in a claim. A wait that names no stop and whose predicate never
  comes sleeps for ever: `deadlock` (`stops.dg`'s `deaf`), which `danger prove` settles by the lock ranks when every
  wait is for a lock. A transition that changes what a wait reads and does not say `notifies` is a lost wakeup.
- **C++.** `danger::host::StopSource<Stop::S, Host>` (`DANGER_STOP_S(Host)`): `stop()` sets the flag, then wakes
  each wait registered on it; a wait registers at its start and checks the flag under its cell's wake mutex
  before each sleep, so no stop is missed, and a stop before the wait ends it at once. A wait `unless S` takes its
  stops after the held mutex, in the model's order, as `StopSource<Stop::S, Host> &`: passing another stop does
  not compile. `[[nodiscard]] bool wait_W(held, stops.., cells.., args)` and `wait_W_until(held, deadline,
  stops.., cells.., args)` return whether the predicate held; a wait with no stop and no deadline is `void`. An
  atomic cell's members take no mutex. Every wait sleeps on the cell's `detail::Waker` (a leaf `std::mutex` and a
  `std::condition_variable`), checks its predicate and stops under it, and lets the held mutex go only while it
  sleeps; a `notifies` transition takes the wake mutex after its change. The locks a thread may take meanwhile
  are ordered held mutex, then a stop's registry, then the wake mutex, and nothing waits while it holds the
  wake mutex, so the waits add no deadlock to the model's locks.
- **Refusals.** A wait with no deadline, under a leveled lock of the locks header other than the one it releases,
  calls `Host::unguarded(Cell)` and aborts (the model refuses it: it may not end); an atomic cell checks it when the
  header has `--locks-include`. Dropping a stoppable wait's outcome is `-Wunused-result`, a guarded wait without its
  mutex is `-Wthread-safety`.
- **Trace hooks.** A Host may declare any of `static void waiting(Wait, const void * cell) noexcept` (before each
  sleep, under the wake mutex: take no lock of the model), `woke(Wait, const void * cell, Woke how)` (as it
  returns: `ready`, `timed_out` or `stopped`), `notified(Cell, const void * cell)` and `stopped(Stop, const void *
  source)` (the first `stop()`); one it does not declare is not called. `wait_names` (`"sync_state.progressed"`),
  `stop_names` and `woke_names` are the strings a trace writes.

**Cost** (not measured): a wait that finds its predicate true takes the wake mutex once; a notify takes it once
more than `notify_all` alone; a stop walks its registered waits under its registry's mutex.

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
  POOL.busy() == 0)`. `A.released()` reads in claims and code. So "no task outlives what it captures" is checked on
  every schedule and proved like any invariant.
- **C++.** `danger::host::Anchored<Anchor::parts, Host>` is the resource's member (`DANGER_ANCHOR_parts(Host)`).
  `danger::host::Task<Work::merge_task, Host, Holder>` wraps a task holder (ClickHouse's
  `BackgroundSchedulePoolTaskHolder`) and is constructed with the anchors the model says it captures, in order (a
  `static_assert`): `task->activate()`, `->activateAndSchedule()`, `->schedule()`, `->scheduleAfter(ms)` and
  `->deactivate()` forward to the holder, so code written for the holder keeps working. It is active from its
  construction, as the model's task is, and while active it counts as a user of each anchor; its destructor
  deactivates it. `danger::host::Job<Work::fetch, Host>` is a token a job's closure captures by value; each copy
  counts as a user until it is destroyed. An anchor destroyed, or `release()`d, while any user remains calls
  `Host::outlived(Anchor, user)` with the name of a task or job that still uses it and aborts; so does activating a
  task, or making a job, on an anchor already released. The check fires at the first destruction in the wrong order,
  on every run, not only when a race lands. Declare the anchors before the tasks, so the tasks go first.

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

## 5. Effects and their trace events

An effect the model declares (`effect s3_put(key: u64) by S3.put blocking;`) is a request the C++ performs. Its
trace event is emitted with it, so the C++ cannot perform the effect without its event, and a trace names only the
effects the model has:

```cpp
struct Storage
{
    bool put(const danger::host::Performing<danger::host::Effect::s3_put> &, std::uint64_t key);  // the S3 PUT
};
bool ok = danger::host::effect::s3_put<Host>([&](const auto & token, std::uint64_t key) { return storage.put(token, key); }, key);
```

- **C++.** For each effect, `danger::host::Perform<Effect::E, Host>::call(perform, args..)` and its shorthand
  `danger::host::effect::E<Host>(perform, args..)`, with the model's arguments as `bool` and `std::uintN_t`:
  `Host::begin(Effect::E, args, count)` (the arguments as `std::uint64_t`, in the model's order), then
  `perform(const Performing<Effect::E> &, args..)`, the host's implementation, then `Host::end(Effect::E)` as the
  call returns or throws; the call returns what `perform` does. `Performing<E>` has a private constructor that
  only `Perform<E, ..>` may call, and no copy: an implementation that takes one runs only inside the call that
  records its events, and an implementation of one effect cannot be given another's. A blocking effect, when the
  header has `--locks-include`, first calls `danger::locks::blocking<Host>(Effect::E)` (when `Host` has
  `held_across`), so a lock the model does not hold across it is refused before the event. `Effect`,
  `effect_names`, `effect_arity`, `effect_arg_first` and `effect_arg_names` are the tables a trace writes, in the
  order of `danger::locks::Effect`. An argument that is not a `bool` or `u8` .. `u64` is refused: the event could
  not record it.
- **The trace.** A Host writes one JSON object per event, the lock events of `danger locks --trace` and:

  ```
  {"thread": 7, "op": "begin", "effect": "s3_put", "args": [3]}
  {"thread": 7, "op": "end", "effect": "s3_put"}
  {"thread": 7, "op": "transition", "name": "drop_state.tomb"}
  {"thread": 7, "op": "woke", "name": "sync_state.progressed", "how": "stopped"}
  {"thread": 8, "op": "stop", "name": "shutdown"}
  ```

  The host ops are `transition` and `refused` (a transition, `CELL.T`), `wait` and `woke` (a wait, `CELL.W`, or
  its cell), `notify` (a cell), `activate`, `schedule` and `deactivate` (a task), `job_start` and `job_end` (a
  job), `anchor_release` (an anchor) and `stop` (a stop): the vocabulary of a downstream engine's recorder.
- **`danger trace check FILE.dg TRACE.jsonl [--json]`** replays the lock and effect events as `danger locks
  --trace` does (the order, a blocking effect under a lock), checks that each `begin` gives its arguments as the
  model declares them (their number, and each in its type's range), and that every host event names one of the
  model's. It exits 1 at the first event that does not, with the rule `undeclared`: an S3 delete that no
  declaration names is found at its first event, not guessed at by a conformance check later. It exits 4 for a
  line that is not an event.

## 6. Budgets: the cost claims at run time

A budget is a claim of the model that bounds a count: "at most one sync per installed view". Its counter lives in a
cell, so the C++ changes it only through the cell's transitions, and a transition can say that it counts an effect,
so the C++ cannot perform the effect without counting it:

```
effect keeper_sync(p: u64) by Keeper.sync blocking;
cell sync_budget {
    var syncs: u64 = 0;
    var views: u64 = 0;
    transition installed() { views = views + 1; }
    transition synced() counts keeper_sync { syncs = syncs + 1; }
    budget sync_coalesced: syncs <= views;
}
proc sync { keeper_sync(1); }                     // is `sync_budget.synced(); keeper_sync(1);`
```

- `budget NAME: COUNTER <= BOUND;` (or `<`): `COUNTER` is an integer var of the cell, `BOUND` an integer expression
  over its vars, params and literals, as a transition's right sides are. It is the model's `invariant NAME:
  sync_budget.syncs <= sync_budget.views;`, checked and proved like any invariant: nothing about the claim changes.
- `transition T() counts E [when G] ..`: each call of the effect `E` in a proc, task, job or callback takes `T` first,
  as `CELL.T();` does (a false guard is `CELL_T_refused`). A call of `E` is then a statement, `E(..);` or `let x: T
  = E(..);`. `T` takes no arguments, its cell is an atomic one (not `guarded by`), and one transition counts `E`.
- **C++.** `Budget`, `budget_names`, `budget_claims` (`"syncs <= views"`) and `budget_cell` name every budget.
  `danger::host::budget::NAME` has `id`, `strict`, `count_of(snapshot)`, `bound_of(snapshot)`,
  `within(snapshot)`, and `count(cell)`, `bound(cell)` (for a guarded cell, `count(cell, held)`). Each transition of
  the cell that assigns a var a budget reads checks the budget on the state it stores; when it is over, it calls
  `Host::over_budget(Budget::NAME, count, bound)` and then aborts, unless the build defines `NDEBUG` (a Host's
  `static constexpr bool abort_over_budget` overrides that either way). A transition of an atomic cell calls it
  after its compare-and-swap, a cell under a mutex under it. So the first transition that takes a count over its
  bound names the claim, in the thread that did it.
- A counted effect's call takes the cell first: `danger::host::effect::keeper_sync<Host>(sync_budget, perform, p)`
  (`Perform<Effect::keeper_sync, Host>::call(cell, perform, p)`) takes `synced()` and then records the begin, as the
  model does. An implementation that takes a `Performing<Effect::keeper_sync>` runs only inside that call, so a
  host that performs the effect counts it, and a call without the cell does not compile.
- What a budget does not see: a count kept in C++ outside the cell (a hand-written `++syncs`) is not this budget's.
  A claim over many cells, or over `shared` and `aux` state, is not a budget: move its counters into one cell.

## What is checked where

| Property | Model | C++ |
|---|---|---|
| Only the model's transitions change a cell | The vars are written only by its transitions | Private storage: a hand-written store does not compile |
| A transition's guard holds when it is taken | `NAME_T_refused` is an invariant, checked and proved | `Host::refused` (`LOGICAL_ERROR`), then abort |
| A guarded cell is used under its lock | The compiler checks the `lock` block | `-Wthread-safety` at compile time; `Held` at run time (`Host::unguarded`) |
| A wait's predicate is the model's | The wait statement is the cell's | The predicate is emitted; the caller passes none |
| A change notifies | `notifies` is part of the transition | The emitted transition notifies |
| A stop wakes every waiter that names it | `CELL_lost_wakeup`, whose condition has the stop | The wait checks its stops under the wake mutex; `stop()` wakes every registered wait |
| A stoppable wait's outcome is handled | A call without `let ok` is refused | `[[nodiscard]]` |
| No task or job outlives what it captures | `T_within_A` invariants | `Anchor` refuses a destruction with users left |
| An effect is performed with its event | The model declares the effect | Its implementation takes a `Performing<E>` only the traced call makes; `trace check` refuses an undeclared one |
| A budget's count stays within its bound | `budget NAME` is an invariant, checked and proved | The cell's transitions check it: `Host::over_budget`, then abort (debug) |
| A counted effect is counted | A call of `E` takes `T` first | `effect::E<Host>(cell, ..)` takes `T`; only it makes `Performing<E>` |
| Shutdown, DROP and watches make progress | Liveness proved for every length of run | Follows from the above: the C++ is the model's transitions |

## Limits

- A cell's transitions are straight-line code over its own vars: no loops, no effects, no other cell's vars. A
  protocol that needs two cells to change together gets one cell.
- A cell wider than 64 bits is several words in the model, stored one after another by a transition; a claim, or a
  reader of two vars in different words, can see some of the words changed, which the C++ (one struct under a mutex)
  never shows. That adds runs and removes none, so what is proved holds; keep a cell within 64 bits where you can.
- A stop is one flag in the model: a per-query `StopSource` of C++ is `stop S;` of the query's model, and a model of
  many queries, each killed on its own, needs a stop per query. `S.stop()` notifies every cell with a wait `unless
  S`, so it may wake waiters that do not name it; they check again and sleep, as on a spurious wakeup.
- The emitted predicate of a wait reads only the cell's vars, its arguments and atomic cells. Data that a lock
  protects but no cell holds stays hand-written, and so does the predicate that reads it.
- A transition or wait of a guarded cell in a `callback` body is refused even when the callback is fired inline
  under the mutex: the check reads the callback's own text.
- `trace check` judges the names of the host events and the order of the lock and effect events, not the
  host events' order: a `woke` without its `wait`, or a transition the cell's guard forbids in the state the
  trace reached, is not yet found. Only waits, notifies and stops call a Host hook; the transitions, tasks and
  jobs record no event of their own yet.
- Timestamps and counters kept for display (`last_synced_at`, a metric) are not protocol state and stay hand-written.
- The task wrapper checks lifetimes at activation, deactivation and destruction. It can't see a hand-written lambda
  that captures by reference something that no anchor names; the lint and TSan stay for those.
