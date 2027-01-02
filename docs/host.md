# The host: time, condition variables, tasks, pools and callbacks

A server's concurrency is more than its locks. It has threads that sleep for a time, condition
variables that can lose a notify, scheduled tasks that a pool runs one at a time, thread pools
that reject work when their queue is full, and callbacks that a foreign thread delivers, sometimes
synchronously inside a call that already holds a lock. Danger has a word for each of these, so a
model can say what the C++ does and `danger check` can find the schedule that breaks it.

Every form here is sugar. The parser rewrites it into ordinary Danger (`shared`, `lock .. until`,
`choose`, `aux`, procs) before the rest of the compiler sees it, in
`crates/dangerc/src/parser/host.rs`. So everything the checker already does (traces, `audit`,
`expect`, variants, the compiled checker) works on it unchanged.

| Form | What it models |
|---|---|
| `clock;` | Time. Needed by `sleep`, `wait .. for D` and `schedule T after D` |
| `sleep for D;` | `std::this_thread::sleep_for(D)` |
| `condvar NAME [spurious N];` | A `std::condition_variable`. `N` spurious wakeups at most in a run |
| `wait CV until COND [for D];` | `cv.wait(lk, pred)` or `cv.wait_for(lk, D, pred)` |
| `wait CV once until COND [for D];` | `if (!pred) cv.wait(lk);`: one wakeup is trusted |
| `let ok = wait CV until COND for D;` | The `bool` that `wait_for` returns: `COND` when it woke |
| `notify_one CV;`, `notify_all CV;` | `cv.notify_one()`, `cv.notify_all()` |
| `pool NAME threads T [queue Q];` | A pool of `T` threads: a `BackgroundSchedulePool`, or a `ThreadPool` with a queue of `Q` |
| `task NAME [on POOL] { .. }` | A `BackgroundSchedulePool::TaskHolder` |
| `schedule T [after D];` | `task->schedule()`, `task->scheduleAfter(D)` |
| `deactivate T;`, `activate T;`, `activate_and_schedule T;` | The same `TaskHolder` methods |
| `job NAME[(x: u64)] on POOL [where EXPR] { .. }` | What a job submitted to a `ThreadPool` runs, and what its argument is |
| `submit JOB(e);` | `pool.scheduleOrThrowOnError(..)`: a full queue is an assertion, `CANNOT_SCHEDULE_TASK` |
| `let ok = submit JOB(e);` | `pool.trySchedule(..)`: rejection is the value `false` |
| `join POOL;` | `pool.wait()`: until no job is queued or running |
| `events NAME capacity C;` | A foreign thread (Keeper's event thread) that runs callbacks in order, at most `C` queued |
| `callback NAME[(x: u64)] on EVENTS { .. }` | A watch or reply callback |
| `fire CB(e);` | Queue `CB` on its events thread |
| `fire CB(e) inline;` | Run `CB` now, on this thread, under whatever it holds: synchronous delivery |
| `effect E(..) by S.a blocking for D;` | A request that takes up to `D` ticks: a Keeper multi, an S3 PUT |
| `effect E(..) by S.a blocking faults;` | A request that may lose its session, or take effect and lose its reply: `E(..)` is whether the reply came |
| `acquire S(K) for D { .. } else { .. }` | A semaphore's acquire with a deadline: `LaneLease` with a timeout |
| `cell NAME [guarded by M] { var ..; transition ..; wait ..; }` | A component's protocol state and the only transitions that change it, emitted as C++ by `danger host --header` ([host-emit.md](host-emit.md)) |
| `NAME.T(..);`, `let ok = NAME.try_T(..);`, `NAME.wait_W(..);`, `NAME.V` | Take a transition (a false guard breaks `NAME_T_refused`), try it, wait for a predicate under the guard, read a var |
| `anchor A;`, `task T .. captures A { .. }`, `release A;` | A resource tasks and jobs use; `T_within_A` says none outlives it |
| `stop S;`, `wait W(..) until P unless S;`, `S.stop();`, `S.stopped()` | A query's cancellation or a server's shutdown: every wait that names it ends, with the outcome `false` |
| `budget B: V <= BOUND;` in a cell, `transition T() counts E { .. }` | A cost claim over a cell's counter, an invariant the C++ checks as the cell changes; each call of `E` takes `T` first ([host-emit.md](host-emit.md#6-budgets-the-cost-claims-at-run-time)) |

In claims: `T.scheduled()`, `T.running()`, `T.active()`, `T.delayed()`, `CV.waiters()`,
`POOL.free()`, `POOL.queued()`, `POOL.busy()`, `EVENTS.queued()`, and who holds a lock and who is
inside a request: `m.held()`, `m.held_by(p)`, `m.held_by(p[k])`, `ms[i].held_by(p)`,
`p.in_effect(E)`, `p[k].in_effect(E)` ([below](#who-holds-a-lock)), and of a user thread `P` (or `P[i]`):
`CV.sleeping(P)`, it sleeps on `CV`, registered and not yet woken, and `CV.timed(P)`, it waits on `CV`
with its timeout still to run out. The last two are for the lemmas of a proof (see below).

The examples are the fixtures in `crates/dangerc/tests/fixtures/host_exec/`. Each states its
verdicts in `expect` lines, and `danger test` runs them.

## Time

Time is discrete, and it passes only when nothing else can happen. The `clock` is a proc with the
modifier `idle`: an idle proc may take a step only in a state where no fair, non-idle proc can take
one. Each step of the clock is one *tick*. It counts down every armed timer by one and wakes the
threads and tasks whose timer ran out. Local work takes no time, and that is the usual
assumption of a timed model, *maximal progress*: a thread that can run, runs before time passes.
So in `clock.dg` the busy proc finishes all three of its steps before the sleeper's first tick,
and `invariant zero_time` holds.

Timers are relative counters (ticks left), not absolute times. So the state space stays finite.
A model with a clock is still a finite graph, and every check is still decidable. Nothing about
the clock is approximate: the explorer runs every schedule, with every tick placed at the only
points where maximal progress lets one fall.

What a tick does not model: a thread that takes time to compute, or two clocks that drift. A
`sleep for 1;` in a loop is the way to say that a step takes time.

### `within K ticks`

```
property recovered: true leads_to seen within 2 ticks;
```

`P leads_to Q within K ticks` holds when every run, from every state where `P` holds, reaches `Q`
before more than `K` ticks pass. It is checked in two parts:

1. The plain `P leads_to Q`, under the program's fairness, as for any `leads_to`.
2. The longest path from a `P` state to a `Q` state, counting only the clock's steps. The checker
   finds the strongly connected parts of the graph that avoid `Q`. A cycle there that contains a
   tick can pass time for ever, and the claim breaks. A cycle with no tick in it is left to
   fairness, which part 1 already judged. What remains is acyclic, and its longest tick-weighted
   path is the bound.

So "every wait ends within B or with a timeout outcome" is a `within B ticks` claim, and it is
exact for the model's values. The ticks the clock takes to reach its first statement are not
counted.

`within K` without `ticks` is a bound on steps, not on time.

### Progress for every length of run

`danger check` judges a `leads_to` over the model's values. `danger prove` proves it for runs of every
length by a measure of what is left to do: while the answer is due no step raises it, and some fair process
can always step and lower it. The prover looks for the measure itself; a claim may give one:

```
property served: statement.at(wants_lane) leads_to statement.at(got_lane) decreases 3 - work, (!go) as u64;
```

`decreases E1, E2, ..` is a lexicographic measure: each `E` an unsigned integer over the state, the first
the most significant. It is checked by the same conditions as one the prover finds, and tried first. An
entry may wrap (`3 - work`): it is still a number of the state, which is all the conditions ask of it. The
helpers that lower it are still found by the prover. A measure that the conditions refute is said, beside
the reason the prover's own search gave.

A promise is proved given that no step panics: a step's panic is a failed assertion, which ends the run and
is the `panic` claim's counterexample, so the runs that matter to the promise are those with none, and the
verdict says "up to the first panic" until `panic` is proved. A claim that the prover does not prove, or
does not attempt, is listed in `unproved` with the reason. A promise that holds in every state of the model
(the guard `SCEN != k ||` of another scenario) is proved at once.

A bypass bound says how often a waiter may be overtaken:

```
property bg_yields: statement.at(wants_lane) overtaken by background.at(enter) at most 2 until statement.at(got_lane);
```

`W overtaken by E at most Y until D`: from a state where `W` holds until one where `D` does, `E` becomes
true at most `Y` times. It is a safety claim. Every step keeps the count in two `aux` words
(`__dg_over_NAME`, and `__dg_over_NAME_on` that says the waiter waits), so a trace shows it, and the claim is
`invariant NAME: __dg_over_NAME <= Y`: `danger check` judges it on every state and `danger prove` proves it
by induction, with lemmas that may read the count. A step counts when the waiter waited before it, `E` was
false before it and true after; the count goes back to 0 when `D` holds. It stops at `Y + 1`, which is
already a violation, so a search of a model that overtakes for ever ends.

## Time under a lock

A lock held across a slow request is a convoy: every thread that wants the lock waits as long as
the request. `effect E(..) by S.a blocking for D;` makes each call of `E` take up to `D` ticks in a
model with a clock (the explorer tries every number from 0 to `D`), before its action, while the
caller holds what it holds. A lock that says `held across E` may be held across it, as for any
blocking effect, and then the wait behind the lock is a `within K ticks` claim:

```
effect keeper_multi() by Keeper.multi blocking for REQUEST;
shared session_mutex: Mutex<u64> level 5 held across keeper_multi "the allocation's request runs under it" = 0;
property convoy_bounded: reader.at(wants) leads_to reader.at(got) within REQUEST ticks;
```

`convoy.dg` checks it, and its variant with a request one tick longer breaks it.

`sleep for D` and `wait CV until COND for D` under a leveled lock are refused unless the lock says
`held across sleep "WHY"`: time passes while it is held, and the reason is listed with the other
exceptions. A wait without a timeout (`wait CV until COND`, `deactivate T`) stays refused under a
leveled lock: it may never end. A wait for the clock always ends, since the clock holds no lock but
the host's leaf, so none of these adds a deadlock to the level argument (S6). In a native build a
`blocking for D` call takes no model ticks: it is the host's call.

## Requests that fail

A Keeper or S3 request can fail in two ways the caller cannot tell apart: the session is lost before
the request takes effect, or the request takes effect and its reply is lost. `faults` says so:

```
effect keeper_multi(op: u64, id: u64) by Keeper.multi blocking for REQ faults;
effect keeper_connect() by Keeper.connect blocking for REQ faults(lost);
```

A call of an effect with `faults` is a `bool`, whether its reply came, and the explorer tries every
outcome at every call: the reply came, the request was lost (`lost`: the spec's action does not run),
or it took effect and the reply was lost (`unknown`: the action runs and the call is `false`).
`faults(lost)` and `faults(unknown)` allow one of the two; `faults` is both. Such an effect gives no
`-> R` or `returns VAR` of its own and does not `wait`. `faults` goes after `blocking` or
`blocking for D`, and the call takes its ticks whatever its outcome.

What a failure must not break is then a claim about the state, and the faults are the runs that put it to
the test:

- **A retry keeps its identity.** Make the identity data: the spec's action takes it and
  deduplicates by it, and a claim compares the identity each attempt sends with the first one's.
  `faults.dg` creates a row once with a retry that keeps its id, and its variant that draws a fresh
  id for the retry creates it twice and breaks both claims.
- **The loss path releases everything.** A label on the path, `lock` and holder claims:
  `invariant released: !client.at(backoff) || !lane.held_by(client);`.
- **No reconnect under a lock.** `!(p.in_effect(keeper_connect) && m.held_by(p))`; the compiler already
  refuses a leveled lock held across a blocking effect that it does not list in `held across`.

A native build calls the host's function and reads its answer as the reply, as for any effect.

## A semaphore's acquire with a deadline

```
acquire lanes for WAIT { /* holds a lane */ } else { /* TIMEOUT_EXCEEDED */ }
acquire lanes(K) for WAIT { .. }            // no `else`: a timeout does nothing
```

waits at most `WAIT` ticks for the units under the semaphore's lock, and runs the `else` block when
they did not come. It is a condition-variable wait on the semaphore that every release of it
notifies, so a release wakes it at once. The wait is the semaphore's leveled acquisition: legal
under higher locks, and the units it gets are held for the block as `acquire`'s are. A holder that
lets go at the tick the deadline falls races the timeout, as in C++. `timed_acquire.dg` checks
both outcomes. A semaphore at level 0 is refused, for its release takes the host's lock, which is at level 0.
The semaphore's `NAME_conserved` lemma counts the units of a timed acquire that got them. In a model of
many processes `danger prove` may leave it open ([what is not yet proved](#what-is-checked-and-what-is-not)).

## A join under a lock

`join POOL` under a leveled lock is legal when POOL's jobs take only leveled locks strictly below
every lock the joiner holds, and wait for nothing else but the clock (a timed wait, `sleep` or a
`blocking for D` call, which each held lock must then say `held across`) and the units of a lower
semaphore. A job that calls a blocking effect needs `held across` it on the joiner's locks too.
The join then extends the joiner's chain of acquisitions by the jobs', and the level argument still
rules out a deadlock. Anything else is refused with the job's statement: a job that takes the held
lock itself, a lock with no level, a wait with no timeout, a `waits` effect, a `receive`.
`join_locked.dg` holds a partition's mutex while its fetch jobs take lanes.

## Who holds a lock

A claim reads the explorer's own state, with no holder bit kept by hand:

| Form | True when |
|---|---|
| `m.held()` | some thread holds the mutex `m` |
| `m.held_by(p)`, `m.held_by(p[k])` | the process `p` (any member of a set), or `p[k]`, holds it |
| `ms[i].held()`, `ms[i].held_by(p)` | the same for an element of an array of locks |
| `p.in_effect(E)`, `p[k].in_effect(E)` | the thread is inside a call of `E`, a `blocking for D` effect, while its ticks pass |

A task, an events thread or a pool counts as a process (`POOL.in_effect(E)`: any of its workers).
A semaphore's units have no holder: `*lanes` is how many are free. `in_effect` of an effect with no
`for D` is refused, since such a call is one step and nothing is ever inside it. A lock held only
within one step is never seen held: in the coarse atomicity mode a lock block with no interleaving
point inside is one step. "No convoy" is then generic: `invariant no_convoy: !(b.at(wants) &&
m.held_by(a) && a.in_effect(keeper_multi));`. `danger prove` reads them from where each thread
stands: a lock is held by a thread whose position is inside its block, and a thread is in `E` while
it waits out the ticks of a call of `E`. It refuses them over a process set sized by a param.

## Scenarios

A model of several mechanisms is several scenarios, and a proc that does nothing in a scenario still
takes steps in every interleaving. The pattern that keeps them apart:

```
param SCEN: u64 = 0;
model lanes { SCEN = 1; }
model merge { SCEN = 2; }
proc insert dormant { .. }           // every scenario proc is `dormant`
proc main {
    if SCEN == 1 { start insert; start alter; }
    if SCEN == 2 { start merge_starter; start part_fate; }
}
property lane_wait_bounded: SCEN != 1 || insert.at(wants) leads_to SCEN != 1 || insert.at(got) within 1 ticks;
expect [] model lanes => pass;
```

A dormant proc that is never started takes no step, so it adds no interleavings. A claim of one
scenario names it on both sides (`SCEN != 1 || ..`), or it would be judged, vacuously, in the others.

`danger prove --model lanes` proves the scenario that the model selects. A `start` in a process that is
not dormant, in no loop and under `if`s that read params and literals only, is settled before the proof:
a process it starts at the model's values takes its first step only once its starter has run the
`start`, as in the explorer, so what the starter does before the `start` comes first (in `model
shutdown` of host_fixed.dg, `main`'s `lifecycle.start()` before `shutdown`'s `stop_admission`); one it
does not start never steps, and the params those `if`s read are held at the model's values. A process
that two `start`s run, or one that a member of a set starts, is refused, since a second `start` is a
panic. A claim or a lemma can say how far a starter has got with `main.after(LABEL)`
([syntax.md](syntax.md#properties)): past the `if` of its scenario, `main` is after a label in that
`if`'s branch, since the held params decide it. The other params stay symbolic, and only the unnamed
`model { constraint .. }` bounds them. Any other `start` is refused.

## Condition variables

```
condvar ready_cv;
lock g = m { wait ready_cv until *g; }
```

`wait CV until COND;` is a statement of the body of a `lock` block, and it releases that lock while
it waits, as `cv.wait(lk, pred)` does. It may not be nested in an `if`, a loop or an inner block,
and a block has one `wait` at most. Statements before it run once, before the first check.
Statements after it run once, after the wait ends, still under the lock. A `let` before the wait,
or a `break`, `continue` or `return` after it, is refused, since the wait is a loop of its own.

A waiter checks `COND` under the lock. If it is false, the waiter registers on the condition
variable and releases the lock in one step, so a notify between the check and the sleep cannot
happen. It sleeps until a notify, a timeout or a spurious wakeup. Then it takes the lock again and
checks again. `notify_one` wakes one waiter, chosen by the explorer among all of them.
`notify_all` wakes them all. A notify with no waiter does nothing, as in C++.

### The lost-wakeup verdict

Each `condvar NAME` adds `invariant NAME_lost_wakeup`. It breaks when a thread sleeps on `NAME`
for ever although `COND` is true. That is the bug of a notify that comes before the change it
announces, or before the waiter registers (`lost_wakeup.dg`, `backstop.dg`).

The checker sees it this way. When no fair process can move and no timer is armed, the clock takes
one more tick, a *stall*. A stall wakes each thread that waits on a condition variable without a
timeout. The thread checks its condition. If `COND` is true, nothing was ever going to wake it,
yet it should be awake, and the invariant breaks with the trace. If `COND` is false, the thread
goes back to sleep for ever, and the run is a deadlock or a broken liveness claim as usual.

Since an armed timer stops the stall, a wait with a timeout never reports a lost wakeup: its
timeout is the recovery.

A process that goes on for ever, such as a daemon in a loop or a task that schedules itself, stops the
stall too. So where a model has a process that may, the claim is also judged in every state: no thread
sleeps on `NAME` with `COND` true and its lock free, once every thread that notifies `NAME` has passed
its last notify or sleeps on `NAME` itself, and no other waiter of `NAME` is awake. Nothing can wake such a
thread any more. That judges a `COND` that is true only for a while, too: a change that makes it true and
back, with no notify after it, breaks the claim.

What is left: a thread that notifies `NAME` in a loop without an end, such as a worker whose jobs notify,
has no last notify. A wakeup that is lost beside it is seen only where a run comes to rest, or while it
sleeps on `NAME`. So where no run breaks `NAME_lost_wakeup`, `check` and `prove` leave it undecided, and the
reason names the condition variable, the thread that notifies for ever and the process that may go on. A
loop that waits for a lock at each turn counts as one that may go on. The claim is also undecided for a `COND`
that does more than a claim can read. Give the thread a last notify, in a loop that ends, or write
`accept NAME_lost_wakeup: "REASON";`, which leaves a lost wakeup of `NAME` unseen.

### Spurious wakeups

`condvar NAME spurious N;` lets the explorer wake a waiter, with no notify, up to `N` times in a
run. `wait CV until COND` checks again and goes back to sleep. `wait CV once until COND` trusts
the one wakeup, as `if (!ready) cv.wait(lk);` does, and goes on with `COND` false
(`spurious.dg`).

### Backstops

```
lock g = changes { wait changed until *g > 0 for BACKSTOP; }
```

`wait .. for D` wakes after `D` ticks if nothing else woke it, as `wait_for` does, and then checks
`COND` once. A deadline that runs out while the waiter is awake (notified, and waiting to take
the lock again) is kept: the wait it goes back to ends at once with the timeout (`deadline.dg`). When a timeout finds `COND` true with no notify, the notify was lost and the backstop
recovered it. Such a condition variable gets `cover NAME_backstop`, which prints `COVERED` when
some run reaches it. "A lost notify is recovered within the backstop period" is then a claim like
`true leads_to seen within BACKSTOP ticks`, which `backstop.dg` checks, and which breaks with a
bound one tick too short.

## Tasks

`task NAME [on POOL] { .. }` follows `BackgroundSchedulePool`:

- `schedule T;` marks the task scheduled. A scheduled task runs once, on a free thread of its pool.
  Scheduling it again before it runs does nothing more.
- A schedule while it runs makes it run once more after this run.
- A task never runs on two threads at once.
- `deactivate T;` waits for a run in progress to end. After it, no run begins, and `schedule` does
  nothing, until `activate T;` or `activate_and_schedule T;`.
- `schedule T after D;` runs it `D` ticks later, unless something schedules it sooner.

A pool's `threads T` bounds how many tasks run at once. A task with no `on POOL` has a thread of its
own. The body may not `return`, `break` or `continue`. `task.dg` checks each of these.

## Thread pools

`pool NAME threads T queue Q;` with `job` items is a `ThreadPool`: `T` worker threads and a queue
of at most `Q` jobs waiting. `submit` adds a job to the queue. When the queue is full, the job is
rejected: `submit JOB(e);` breaks an assertion named `CANNOT_SCHEDULE_TASK`, and
`let ok = submit JOB(e);` makes `ok` false, an outcome the model must handle. `join POOL;` waits
until no job is queued and none runs. A worker takes jobs in the order they were queued. A job's
argument is one integer, `x: u64` or a smaller unsigned type, and the job gets every bit of it.
`where EXPR` says what the argument may be: each `submit` asserts it, and the job's body may rely on
it. A pool has at most 255 jobs, `events` at most 255 callbacks and a program at most 255 condition
variables.

The pool's workers are `NAME_worker[0..T]`, interchangeable in `danger check`, and `T` may be a param.
The compiler states the pool's own accounting as two lemmas that `danger prove` proves with the model:
`NAME_busy_counted`, that the threads in use are the workers that hold a job, and `NAME_queue_fits`,
that the queue's length and head fit in it. `NAME_queued_jobs` says that each queued entry is a job
of the pool with an argument its `where` allows, and `NAME_J_argument` that a worker running job `J`
holds such an argument (`pool_jobs.dg`). So a claim about what jobs do, such as a semaphore's
lanes that jobs take (`*lanes <= LANES`), is proved for every `T` with no lemma of the host's words
(`tests/fixtures/host_exec/pool_lanes.dg`). A claim that counts what jobs hold still needs its own
count, as any process set does (formal-induction.md). A `submit` that must not be rejected asserts it
in the step that queues the job, so a `panic` left open shows the queue as the submit found it.

The threads that run jobs, tasks and callbacks are daemons: one that waits for its next job for ever is no
deadlock. One that waits for ever in the middle of a job is. A model in which a job, a task or a callback
waits (`wait` without a timeout, `join`, `deactivate`, `lock .. until`, `load .. until`) gets the process
`__jobs_end`, which waits for all of them to end, and steps only where nothing else can. So a job that
joins its own pool, or one that waits for a job behind it in the queue, is a `deadlock` that names
`__jobs_end`, for `danger check` and for `danger prove`. The lock ranks do not settle `deadlock` for such a
model, since no rank orders a wait for a condition: the prover looks for an induction.

## Callbacks from a foreign thread

`events NAME capacity C;` is a thread that the model does not own, such as Keeper's event thread.
`fire CB(e);` queues `CB` on it, and it runs the callbacks one at a time in order. More than `C`
queued at once is an assertion: raise `C` until the model never reaches it.

`fire CB(e) inline;` runs the callback's body right there, on the thread that fires it, under every
lock that thread holds. That is synchronous delivery, as when a session's finalize calls the watch
callbacks while it holds the sessions mutex. Because it is the same code under the same locks, the
checker finds a lock-order deadlock between the callback and the rest of the program
(`callback.dg`), and the level rules check it like any other code. A callback that fires itself
inline is refused at 16 levels deep.

## A Keeper leader lock, from these parts

`keeper.dg` in the fixtures puts the forms together. A client takes a leader lock as an ephemeral
node. Keeper expires its session `TIMEOUT` ticks after the last heartbeat, deletes the node and
fires the other client's watch on `keeper_events`. The create's reply can be lost, so its outcome
is unknown and the client reads the node back. The claims: never two leaders, and after expiry
the other client leads with no time passing (`within 0 ticks`). The variants break each part: a
lease as long as the session timeout, an unknown outcome taken for success, and a watch that
never fires. `danger audit` finds no break of it that goes unnoticed.

## The locks as C++ types

`danger locks FILE.dg --header OUT.h --guards` writes the header that `--header` writes (the order as
Clang attributes, the names a trace writes; see [cli.md](cli.md)) and then each scalar mutex of the model
as a C++ type, so a host's orchestration locks are the model's code and not code written beside it:

```cpp
struct Throwing : danger::locks::Untraced          // what a refusal does, what a trace writes
{
    template <danger::locks::Lock L>
    static void out_of_order(State &, const void * identity, danger::locks::Lock held) { throw std::logic_error(".."); }
    static void held_across(danger::locks::Lock held, danger::locks::Effect effect) { throw std::logic_error(".."); }
};

class DrainBounds
{
    mutable DANGER_MUTEX_drain_bounds(Throwing);    // danger::locks::Mutex<Lock::drain_bounds, Throwing> mutex DANGER_LOCK_ORDER_drain_bounds
    Word current() const { danger::locks::Guard lock(mutex); .. }
};
```

- **`danger::locks::Mutex<L, Host, Backing = std::mutex>`** is the model's lock `L`, with its level
  (`Mutex::level`). Before `lock()` or `lock_shared()` waits, it asks `danger::locks::Held`, the locks its
  thread holds through this header, whether `may_take` allows `L` under each; if one does not,
  `Host::out_of_order<L>(state, identity, held)` is called with nothing taken, and the thread aborts if
  that returns. A `try_lock` never waits, so it is in no order, as in `--trace`. It is a Clang capability, so
  `std::unique_lock`, `std::shared_lock` and `std::condition_variable_any` work with it, and a wait goes
  through `unlock` and `lock` like any other release and acquire.
- **`DANGER_MUTEX_<lock>(Host[, Backing])`** declares the member the model names (`#[host(class = "C",
  name = "m")]`), with its `DANGER_LOCK_ORDER_<lock>`; put any `DANGER_LOCK_AFTER_`/`BEFORE_` macro after
  it. `danger::locks::mutex::<lock><Host>` is the type by the model's name.
- **An array of mutexes** (`shared parts: [Mutex<u64>; NP] level 60 ascending ..`) is one C++ object per
  element, such as a member of a per-partition struct: `danger::locks::element::<lock><Host>` is the type of
  an element, `Mutex<L, Host, Backing, Nests>`, where `Nests` is true for an `ascending` array, whose
  elements a thread may hold several of (their index order is `--trace`'s to judge), and false for one held
  one element at a time, whose second element is refused like any lock of its own level. An array
  `#[host(class = "C", name = "m")]` has `DANGER_MUTEX_<lock>(Host[, Backing])` for the member `m` of `C`;
  one in no class is a C++ array, which no member macro declares.
- **`danger::locks::Guard<M>`** holds one for a scope where Clang's analysis sees it with any standard
  library (libstdc++'s `std::lock_guard` carries no attributes), so `-Wthread-safety` still refuses the
  order and a call under `DANGER_EXCLUDES_<effect>` at compile time.
- **`danger::locks::Blocking<E, Host>`**, or `blocking<Host>(E)`, goes where a blocking effect begins: a
  held lock that the model does not hold `across` `E` calls `Host::held_across(lock, E)`, and the thread
  aborts if that returns.
- **The `Host`** says what a refusal does and what a lock trace writes: `acquired<L>(state, identity,
  tried)` once the lock is held and `released<L>(state, identity)` before it is let go, where `identity`
  is the `Mutex`'s address and `state` is a `Host::State` kept in the `Mutex` from an acquire to its
  release (so a trace switched on while a lock is held never writes a release without its acquire).
  `out_of_order<L>(state, identity, held)` has the same three, so a Host that traces can write the refused
  acquisition as an `acquire` (one the thread asked for) before it throws, and `danger locks --trace` then
  names the broken order as it would have had the lock been taken.
  `danger::locks::Untraced` writes nothing and aborts on a refusal.

What it checks and what it does not: `Held` is per thread and sees only the locks taken through this
header, so a lock of another kind (an array element, a semaphore, a mutex that stays hand written) is
checked by `-Wthread-safety` and by `danger locks --trace`, not here. A thread holds at most one lock
per level through waited acquisitions, and `Held` keeps 64; more aborts. The check costs a
thread-local walk of the held locks at each acquire: an uncontended lock and unlock of a `Mutex` over
`std::mutex` took 7.4 ns against `std::mutex`'s 5.8 ns, and 8.0 ns with two locks held (clang 19 `-O2`,
aarch64, the 56 locks of a storage engine's host model), so it stays on in release builds. `tests/locks.rs` compiles a host with Clang and
shows both refusals at run time and both warnings at compile time.

## The rest of the host as C++ types

Cells (a component's atomics and the only transitions that change them), waits bound to their predicates, stops,
task and job lifetimes, and each effect with its trace event are emitted the same way, and `danger trace check`
refuses a trace event the model does not declare: see [host-emit.md](host-emit.md).

## How it is built, and what that costs

All the host state is one `shared __host: Mutex<[u64; N]> level 0`: a word per thread, task,
condition variable, pool and events object. Every host statement takes it for one step and never
waits on another lock while it holds it, so it is a leaf. Level 0 lets it be taken under any lock of
level 1 or more, the convention of an effect's spec. A program that takes a host statement under a
lock of level 0 is refused by the level rules, so give such a lock level 1.

The lock steps of the idle clock are whole, one step for each tick, so a tick does not add
interleavings of its own. A model without any host form is not changed at all.

## What is checked and what is not

- **Explored.** Every host form is checked by `danger check` and `danger test`, over every schedule
  of the model's values. `danger audit` skips the code the host forms generate, and breaks only
  the program's own decisions.
- **Holder claims.** `m.held_by(p)` and `p.in_effect(E)` read the checker's state in a check, and
  the threads' positions in a proof.
- **Proved, with lemmas.** `danger prove` reads the host forms. Each thread's word is named by
  where its process set stands, not by `me`; the host array has a constant length; an `idle` step
  carries that no fair process that is not idle can step, and `danger_rt::quiet()` is a choice that is
  true only where no other process can step. Both read the `enabled` of the steps the prover
  follows, so an idle process may step more often there than in the explorer and never less: every
  run of the explorer is one of the proof's. An idle process is fair, as in the explorer.
  `P leads_to Q within K ticks` is proved as two claims: `P leads_to Q`, under fairness, and a count
  of the clock's steps since the oldest unanswered `P` that stays at `K + 1` or below (the asking
  state counts one, and the clock's first step, to its first statement, none). The plain facts rarely
  say why a notify cannot be lost, so say it: in `proved.dg`,
  `lemma told: !(ready_cv.sleeping(waiter) && m) || !setter.done();` is all that
  `ready_cv_lost_wakeup` needs. `clock.dg` proves `zero_time` for every `SLEEP >= 1` with no lemma. A
  machine's handlers still name their thread with `me`, which the prover refuses. Timers are packed
  in 32 bits of a word, so a proof over every value of a `D` in `for D` needs `constraint D < 4294967296;`
  or smaller.
- **Proved for every size.** `examples/server_slice.dg` has statements and a looping merge daemon
  that share a semaphore of lanes, an ascending array of partition locks and a callback fired inline
  under a partition's lock. `danger prove` proves its invariants and the semaphore's
  `lanes_conserved` for every `NS`, `NP` and `LANES`, and `deadlock` by the lock ranks, with no lemma.
  A condition wait with a backstop timer is proved to stay timed with a lemma over `CV.timed(P)`, but
  its `NAME_lost_wakeup` is not yet inductive: the facts about the packed host word that it needs are
  not ones the prover finds, so it is checked over the model's values only. A clock in a model whose
  process sets are sized by params is refused, since the clock's helpers loop over every thread.
- **Progress.** `leads_to` is proved for runs of every length, up to the first panic, with the
  measures of [Progress for every length of run](#progress-for-every-length-of-run); a bypass bound is an
  invariant. Those the prover does not prove are listed in `unproved`, with the reason.
- **Not yet proved.** A semaphore's `NAME_conserved` counts each acquire's units by a flag of the
  acquiring thread. The flag is false wherever the thread is outside the acquire, but the prover has to
  find that fact itself, and in a model of many processes (the host model of a storage engine, a
  dozen scenarios in one file) it does not: the lemma, and the claims that need it, stay open, and
  are checked over the model's values only. So does a claim that only time makes true, such as a
  wait that ends before its deadline because the holder's work is shorter.
- **Native builds.** The clock is `#[model]`: in a native build timers never fire, and `sleep` and
  timed waits wait for a notify alone. The other forms build natively as the locks and loops they
  expand to, which is a model of the C++, not a replacement for it.
- **Limits.** A job's or callback's argument is one integer. `wait` is one per `lock` block. The
  interpreter does not run `danger_rt::quiet()`, so a model with a clock is checked by the
  compiled checker.
