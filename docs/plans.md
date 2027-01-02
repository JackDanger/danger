# Effect plans and closed executors

Use `danger plan` when the overlap itself is a requirement. Unlike `depth!` and
`work!`, this checks a graph, not arithmetic describing a proposed graph. Try
[the complete executor](plan-example/executor.dg) and [its claim](plan-example/cost.dg):

```sh
danger plan docs/plan-example/executor.dg --json
danger plan docs/plan-example/executor.dg --prove --json
danger plan docs/plan-example/executor.dg --bind small 7,3
danger plan docs/plan-example/executor.dg --trace small docs/plan-example/run.trace
```

Plan modules are a separate `.dg` entry point, not Rust items or `spec` actions.
A single-file version looks like this (save it in its own directory):

```rust
plan install(n: u64, w: Width) {
    let list[n] = effect s3.list;
    let load[n] = effect s3.load after list[i];
    schedule work_conserving(w);
}
claim cost over install {
    paired load after list;
    work[s3.list] == n;
    work[s3.load] == n;
    depth <= 2;
    depth[s3.list] <= 1;
    whenever ready > 0 { active == min(w, ready) }
}
executor Store {
    let small = install(3, 2);
    gate small checks cost;
    expect [serial] small => violates cost.active;
}
```

A serial route is the same shape at width 1, with the same-family chain
selector and the `accept uniform` gap its width-1 clause needs:

```rust
plan persistent(n: u64, w: Width) {
    let head[1] = effect enc.head;
    let tail[n - 1] = effect enc.cont after head[0], tail[i - 1];
    schedule work_conserving(1);
}
claim serial over persistent {
    work[enc.head] == 1;
    work[enc.cont] == n - 1;
    depth <= n;
    accept uniform: "the route runs one worker over a serial chain";
    whenever ready > 0 { active == 1 }
}
```

## Values and edges

A `plan` is a constructor. Bind its immutable result with `let`, pass that
value to a gate or a plant and reinstantiate the same constructor with `--bind`.
Arguments are positional constant expressions; `Width` is a positive `u64`.
The claim uses the plan's parameter names. Counts, policy width and claim right
sides use checked decimal `u64` arithmetic: parentheses, `* / %` before `+ -`,
left associative, plus `ceil_div(a,b)`, `min(a,b)` and `max(a,b)`. Overflow,
underflow, a zero divisor or zero width is invalid. For example a family of
`[ceil_div(n, batch)]` requests and `schedule work_conserving(w * 2);`.

Each `let name[count] = effect resource;` creates one unit request per index
`0..count`, with its own ID. A resource is a name or dotted name, matched
exactly. Append `after` and a comma-separated list of selectors before `;`:

- `list[i]` consumes just the corresponding predecessor, with equal counts.
- `marker[0]` waits for one fixed in-range index (constant expression).
- `load[*]` joins the whole family, including the empty family.
- `tail[i - 1]` consumes the same family's previous member, so `tail[i]` has
  the edge `tail[i] -> tail[i - 1]`; at `i = 0` the term drops. Only the
  family's own name may take this form, with exactly the offset `- 1` after
  `i`; deeper strides (`[i - 2]`) are refused. The DAG survives the
  self-reference: every other selector still names an earlier family, and
  this one names an earlier index of the family itself.

Only earlier families can be predecessors (and a family may follow itself at
exactly `[i - 1]`, as above). Duplicate edges, forward references and
`parallel` assertions are invalid. Declaration order alone adds **no edge**.
Use `paired child after parent;` at the beginning of the claim to require exactly
one indexed input from that parent, rejecting a missing edge, a constant index or
an unnecessary barrier even if sampled work and depth would not distinguish them.
The checker cannot infer necessary data dependencies from resource names.

## What passes

- One `work[resource] == expression;` per distinct resource (even at zero count),
  one `depth <= expression;` and optionally `depth[resource] <= expression;`.
  Depth is longest path in **nodes**, zero for an empty graph. Resource depth
  counts only matching nodes on a path but propagates dependencies through other
  resources. Neither is elapsed time or the round count at finite width.
- The final `whenever` clause above is required. Each round starts with all
  unfinished nodes whose parents finished in earlier rounds. Check that the
  policy and claimed widths agree, and dispatch exactly the smaller of that
  width and the ready count — or with the constant-width form, exactly the
  smaller of that constant and the ready count (`min(E, ready)` and `E` are
  the same check, so `active == min(1, ready)` means `active == 1`). The
  reference run takes lowest IDs first. All selected requests complete at the
  end of the round. No family-local queues.
- One `executor` in the root file. `include "subdir/file.dg";` inside it names
  each other `.dg` file exactly once, relative to the root's directory, using `/`.
  That **whole directory tree** is the manifest boundary. Use a dedicated tree;
  symlinks, missing files, unlisted `.dg` files, empty modules and non-plan
  declarations are refused. Included files declare plans and/or claims.
- Every plan must be instantiated, every value gated exactly once against a
  claim over its plan, and every claim exercised by a gate with a serial plant.
  The plant dispatches the **same nodes and edges** one at a time through the
  same checker. It must actually violate the named utilization clause. Include
  at least one binding per claim with two ready nodes and two lanes. Other
  bindings can cover zero work or width one without their own plant.
- The one exception is the serial clause: `accept uniform: "REASON";` before
  the `whenever` line marks a claim whose utilization width is the constant 1
  (`active == 1` or its `min(1, ready)` twin). No serial run violates width 1
  — the plant is then the honest dispatch itself — so the claim lives with
  that missing plant for the quoted reason, and is still run, checked and
  proved exactly like any other. The accept refuses a parametric clause (a
  `min(w, ready)` selects its own violating widths through the bindings), a
  constant width above 1 (which carries a firing plant), a listing plan, and
  any `expect [serial]` row beside it. A parallel schedule that breaks the
  width-1 clause is still caught: the honest run reports the round.

## Trace and output contract

`--trace VALUE FILE` adds a run with **one nonempty line per round** of
whitespace-separated `id:resource` events. IDs start at zero in declaration then
index order. All nodes must occur exactly once with their declared resources;
parents and children cannot share a round. Different ready-node choices are
legal. With `--bind VALUE N,W` the trace uses those decimal arguments instead.
All declared gates still run. The final run is the additional binding or trace.

Output is always one JSON object (`danger.plan.v1`): `executor`, `root`,
`includes`, `runs`, `pass`. Each run identifies `value`, `plan`, `parameters`,
`claim`, `width`, `required_width`, `nodes` (`id`, `family`, `index`, `resource`,
`after` predecessor IDs), `work`/`expected_work`, `depth`/`depth_limit`,
`resource_depth`/`resource_limits`, `trace` (boolean), `rounds` (arrays of IDs),
`serial_violation` (first witness or null) and `failures`. Exit 0 means all
checks passed, 1 a false claim or surviving plant, 4 invalid input including a
malformed or non-DAG trace (diagnostic on stderr instead of a manifest).

With `--prove`, Danger also proves every claim symbolically over all parameter
values. It asks the solver built into `danger` about exact mathematical integers, builds no DAG, and
adds a `proofs` array (`plan`, `claim`, `status`, `parameters`,
`counterexample`, `failures`) to the JSON manifest. Each proof checks `paired`
dependencies, `Selection::Same` cardinality equality, `Selection::One` index
bounds, duplicate edges, exact `work[resource]`, critical path `depth`,
`depth[resource]`, and policy/claim width positivity and equality. Exit 0 means
all concrete runs and symbolic proofs passed, 1 a false claim, surviving plant,
or refuted proof obligation, 2 an undecided proof, and 4 invalid input.

Without `--prove`, this checks concrete instances, not all parameter values or all schedules.
Each expansion is limited to one million nodes and four million edges. There
are no replies, durations, external effects or native executor here. A passing
reference run does not imply that a host ran it; a supplied trace only witnesses
the listed unit rounds, not the completeness of instrumentation.

## Listing plans: asynchronous statements

See [executor.dg](listing-example/executor.dg) for install, sync, startup,
GC and FINAL. From the Danger checkout:

```sh
cd docs/listing-example
danger plan executor.dg --trace install install.trace --statement s
danger plan executor.dg --trace gc gc.trace
danger plan executor.dg --trace optimize final.trace
```

Instead of `let` families, a plan with just `(w: Width)` can say:

```rust
listing keeper.partitions, keeper.parts;
items s3.list, s3.load;
schedule work_conserving(w);
```

The first request lists partitions. Each returned partition gets one request
for its own complete logical listing. Each of those replies independently
releases chains, one request per stage in written order on the same inputs.
No global partition, page or level barrier. See the [reclamation example](reclaim-example/executor.dg)
for a [fold](reclaim-example/drop.trace) and [page joins](reclaim-example/gc.trace).

- `fold R, S;` one chain per partition, passing its entire sorted listing to
  every stage, even when empty. Each stage does `p` requests, not `n`.
  This is not a cross-partition transaction or a proof of fencing.
  The contract uses mode `fold`, size 0.
- `items A, B; pages(K) C, D;` joins each consecutive page of up to K names
  after its own item chains. In each page, allocate IDs for A then B for
  each sorted name, then C and D with the whole page as inputs. C waits
  for every B in that page and no others. The chunks partition the reply:
  work is `n` per item stage and `pages` per page stage. A path crosses at
  most one item chain and one page chain, so depth here is at most 6
  including both listings. Empty listings release no chains. Contract mode
  `item_pages` has size K and adds `item_stages`, the number of initial
  per-item entries in `stages`.
- `segments C, D;` and `items A, B; segments C, D;` join reply-defined
  ragged segments instead of fixed-size pages. Each partition listing reply
  contains `segment:item` entries where both `segment` and `item` satisfy
  the valid name rules (`:` is forbidden inside either part). Entries are
  sorted lexicographically by `(segment, item)`, and `(partition, item)`
  must be unique across all segments of that partition. Each segment is
  joined independently with no cross-segment barrier: work is `n` per item
  stage and `segments` per segment stage, and depth is `2 + stages`
  (empty listings release no chains). Contract modes are `segments` and
  `item_segments` with `size: 0` (and `item_stages` for `item_segments`).

- `items R, S;` one chain per identity. `p` counts partitions (including
  empty), `n` sums their listing sizes. Identity is `(partition, name)`.
- `pages(B) R, S;` one chain per consecutive batch of up to B (positive)
  names within a partition. `pages = sum ceil(n_partition / B)`. These are
  productive batches, not codec pages. Supply already eligible records.
- `packed(K) R;` K >= 2. Chunk each partition into groups of K with a
  possibly short last group. Carry a singleton without issuing work. Each
  other group gets one chain; its last reply must name one fresh output.
  Replace each group by its result in group order, not completion order.
  Repeat to one survivor per nonempty partition. `groups` counts actual
  chains across all levels, `levels` is maximum reductions in any partition.
  Each level maps m > 1 to ceil(m/K); every item appears exactly once as
  input or carry. No group waits on any unrelated group. B and K are
  constant expressions up to 2^32-1. More stages use comma separation.

### Held partition lanes

Optionally put `hold lane(8) until install capacity(16) blocked(1) pool(8);`
after `items`, `segments`, or `items` followed by `segments`, before `schedule`.
The four constants are the lane
limit L, available lanes, blocked threads per held partition and reserved
pool size. The contract gains `"hold":{"resource":"lane","until":"install","limit":8,"capacity":16,"blocked":1,"pool":8}` only in this case.

For held plans only, record these events exactly once per partition, using
its decimal listing node ID, not its name:

1. Record `SID acquire ID` immediately before the matching partition `start`,
   never for the root or a child. The listing reply frees a request slot, **not**
   the lane.
2. After the listing and all its item and segment stages finish, complete the
   local install and record `SID installed ID`. Even an empty partition needs
   this marker after its `done ID -`.
3. Record `SID release ID` after `installed` and before `end`. Release can be
   delayed and does not require unrelated partitions to finish.

These markers do not consume request slots or add DAG effects.

Start ready item and segment stages before new partitions. At each completion,
`ready` counts active requests, runnable children and at most `L - held`
waiting listings (or the root initially). Thus `active == min(w, ready)`
allows idle slots when lanes are full and no children are waiting. Refill
on release as well as on replies.

For all finite replies, admission alone increases held, only below L; release
removes a held ID. The gate checks `0 < L <= capacity` and `L * blocked <= pool`
using an exact double-width product. To see progress, fix the eventual replies.
There are `1 + p + n * item_stages + segments * segment_stages` requests
(count absent stages as zero), each started and completed once, plus `p` each
of `acquire`, `installed` and `release` in held traces.
Each event reduces the remaining event count, including events not yet revealed.
The root can start at positive width. Thereafter each held partition has an
active listing, an enabled install, or a minimal unfinished stage that is active
or runnable without a lane: no join depends on another partition. If nothing
is active, a runnable child has priority even at saturation. With no holds,
any waiting partition can start. Thus no unfinished state is stuck. Assuming
active requests and enabled installs eventually finish, all partitions release.
This assumes children can progress independently of those blocked threads;
it does not prove fairness of an external pool or bound other users' threads.

### Lanes shared by concurrent statements

The `hold` bound is per statement. When several statements run at once, and code
outside any plan (INSERT, ALTER, DROP) takes the same lanes, declare the set once
in the executor:

```rust
executor Store {
    share lane capacity(16) pool(16);
    user insert lane(1) blocked(0);
    user drop lane(1) blocked(1);
    ...
}
```

When the lanes are a `Semaphore` of a model of the same server, name it:
`share lane capacity(16) pool(16) semaphore(lanes);`. The plan's JSON then says
`"semaphore":"lanes"` in its `share` object, and `danger locks MODEL.dg --plan executor.dg`
counts the plan's statements among the semaphore's users (their capacity must be the
semaphore's), so its `demand` covers the processes and the plans together.

Every held value must then name the same `capacity` and `pool` in its `hold`, and
each `user NAME lane(K) blocked(B);` holds at most `0 < K <= capacity` lanes at once,
each blocking `B` pool threads. However many statements run, at most `capacity`
lanes are held at once, so at most `capacity * max(blocked)` pool threads block, over
every held value and user. The gate checks that this demand, as an exact double-width
product, fits `pool`. Each statement's own `limit * blocked <= pool` does not: two
statements of `lane(8)` hold sixteen lanes. A failure is reported in a top-level
`share` object (`resource`, `capacity`, `pool`, `holders`, `demand`, `trace`,
`failures`) and exits 1. Admission waits are bounded by the argument above: a held
lane depends on no other partition and no other statement, so it is released once
its own requests and install finish.

`--shared FILE` replays the statements of a whole run together. The file has the
`danger.listing.v1` blocks of any held values and users, with their lines
interleaved in the order the host recorded them. `begin VALUE SID` opens a statement
of a held value or a user, and `end SID` closes it. A plan statement's lines are
checked against its own plan exactly as `--trace` checks them, with one change: a
waiting partition is admissible only while fewer than `capacity` lanes are held in
all, so a statement that waits for a lane another holds is not underfill. A user's
lines are `SID acquire` and `SID release`. Taking a lane beyond `capacity` in all, or
beyond a user's `K`, is a protocol error (exit 4), with the line. The `trace` object
reports the statements, how many were open at once (`concurrent`), and the most lanes
(`max_held`) and pool threads (`max_blocked`) held at one point. A trace of one
statement alone is still checked by `--trace`, as if it had the lanes to itself.

A statement that ends has run all of its own DAG, so what it can still owe is another
statement: a DETACH owes its own sync. The executor says so with

```rust
ensures synced on return of detach { runs sync };
```

where `detach` and `sync` are held values or users of the shared lanes. Under `--shared`,
each statement of `detach` must see a statement of `sync` begin after it began and end
before it ends; one that ends without is a failure of the `share` object, `ensures synced:
statement S of detach returns, and no statement of sync began and ended inside it`, with
its line, and exits 1. The `trace` object counts, for each `ensures`, the statements that
returned (`returned`), those that kept it (`kept`) and those an `unless` excused (`excused`).
A name that is no held value or user is a protocol error (exit 4).

```rust
ensures synced on return of detach { runs sync } unless { p == 0 };
```

Each `unless { A OP B }` compares two expressions of the value's plan parameters (`p`, `n`,
`pages`, ..) and arguments at the return, with `==`, `!=`, `<`, `<=`, `>` or `>=`: a return
where one holds owes nothing. A user has no parameters, so an `ensures` of a user has no `unless`.

The generated runtime judges each `ensures` too, at each return. Each statement, and each run of
a user that the host brackets with `danger_plan_user_begin(name)` and
`danger_plan_user_end(name, began)`, takes a tick of one clock when it begins; a statement of
`detach` kept `synced` if a statement or user run of `sync` that began after it has ended. A
broken one panics, naming it, in a build with debug assertions, as a broken cost claim does; a
release build counts it (`danger_plan_broken_count()`) and keeps the first of each handle for
`danger_plan_broken(handle)`. A run of a user is judged by the `ensures` it owes at
`danger_plan_user_end`, which returns 1 when it broke one.

In the generated runtime each handle admits as if it had `capacity` lanes to itself,
until the host says otherwise. Under the host lock, before each `next` or `dispatch`,
call `danger_plan_share(handle, others)` with the lanes that other handles and users
hold now (the sum of their `danger_plan_held`, plus the users' own count). A handle
then issues `acquire` only for a lane that is free in all, and its trace replays under
`--shared`. When any statement or user releases a lane, refill every handle that waits
for one. Without these calls a handle can issue a partition whose lane the host's
semaphore does not yet have, and `--shared` reports it.

### Trace wire format (`danger.listing.v1`)

One or more consecutive blocks for the selected VALUE. Whitespace separates
fields; one event per line. `--statement SID` requires exactly that statement.
Use the actual operation's gated value and expected SID from outside the trace.

```text
begin VALUE SID
SID start ID RESOURCE PARTITION INPUTS
SID done ID REPLY
... more interleaved starts and completions ...
end SID
```

- SID must be unique in the file. SID, partition and item names are 1–1024
  ASCII letters, digits or `._-/`, excluding the token `-`. Encode arbitrary
  keys injectively. `-` means absent partition, no inputs or empty reply.
  INPUTS and REPLY otherwise contain comma-separated names without spaces.
  Root and partition starts have no inputs; only root has absent partition.
  Listing replies are complete sets, sorted bytewise by Danger. Other replies
  must be empty except for packed results. No counts, groups, widths or
  dependencies are accepted as instructions from the trace.
- IDs are canonical decimals from 0 per statement. Root completion assigns
  partition IDs in sorted order. A partition completion allocates its entire
  subtree in level, group, stage order. Starts must match the exact resource,
  partition and ordered inputs. Every ID starts and completes exactly once.
- A completion releases dependencies immediately. Before **each** `done`
  all request slots must be occupied or no admissible request may remain.
  Choose any ready requests subject to held-lane priority. Underfill fails, even
  if work and critical path match. Protocol errors including underfill exit 4.
- In `danger.plan.v1`, select `runs` with `trace:true`; require `pass`, exit 0
  and the expected statement set. Listing runs add `statement`, `contract`
  (`schema`, `root`, `partition`, `mode`, `size`, `stages`), `survivors`
  (partition to name), `all_n:true` and derived `parameters`. Listing `nodes`
  use `partition`, `inputs`, `reply`, `level` (0 for listings, otherwise
  1-based) instead of family/index. `rounds` is empty. Non-trace gates use
  a synthetic ragged fixture (`statement:null`); `--bind` changes only width.

### All-size bounds

Listing gates require structural proofs. `--all-n` also requires them for
static plans with `n: u64`, `w: Width`, `[n]` families and `[i]`, `[i - 1]` or
`[*]` edges (at most once per parent). Both require distinct resources and
policy and claim width `w`. Work claims must literally use the derived
cardinality (`1`, `p`, `n`, `pages`, `groups` as applicable). Depth bounds are
constants, for packed plans `2 + stages * levels` with literal coefficients,
for repeated resource depth `levels`, and — for static plans — affine forms
and the `ceil_div(num, den)` staging rows they commonly carry: the induction
uses each ceiling's domain floor, 1 wherever its numerator is at least 1 for
every binding (a divisor the plan accepts a binding with is at least 1) and 0
for an identically-zero numerator, so the ecosystem staging rows prove in
place. A bound that needs the ceiling above 1 to hold refuses with a pointer
at `--prove`, which decides it exactly. The same exactness runs over the
representable cardinalities: a count or a claim row that subtracts from a
parameter (`tail[n - 1]`, `work[..] == n - 1`) lifts that parameter's minimum,
since lower bindings underflow and the plan refuses them. Unsupported forms
fail closed.

The proof concerns abstract graph work and longest paths for all representable
cardinalities, not sampled schedules, memory capacity or wall time. Static
family depth is bounded by one plus maximum parent depth by induction; an
empty family only shortens paths. Listings add at most two nodes before the
chain; a packed path traverses at most one chain per level (at most 64 levels
for u64 inputs). Distinct resources occur at most once along such a chain.
Concrete gates, plants and replay still run with expansion limits.

### Executor policies

A root executor can also declare pure predicates between listing passes:

```dg
policy retry(done, pending) = !done or pending;
policy blocked = "wrong generation" or "foreign owner";
```

`--emit-runtime` exports these as `extern "C" bool danger_policy_retry(bool, bool)`
and `extern "C" bool danger_policy_blocked(const char *, size_t)`. Use ASCII
policy names. Flag arguments follow declaration order; `!` binds before `and`,
then `or` (no grouping). Tag lists match exact UTF-8 bytes of unescaped
quoted strings. Supply a readable slice for the call (null only at zero length).
Neither form needs a handle or allocates. The host supplies facts and clocks;
the predicates neither advance a listing nor enter its trace or cost proof.

`danger plan executor.dg --emit-tests cpp` (or `rust`) writes a test of each policy: its value from
the model at every input of its flags, or past 12 flags a covering set (all false, all true, each flag
flipped from both, and each `and` clause alone), and for a tag policy each tag and its near misses
(the empty tag, a byte more, a byte less). The C++ file declares the calls, and its
`danger_policy_tests()` prints each input where the runtime differs and returns how many; its `main`
runs it unless `DANGER_POLICY_TESTS_NO_MAIN` is defined. The Rust file is a `#[cfg(test)]` module to
append to the `--emit-runtime` source for `rustc --test`.

```sh
danger plan executor.dg --emit-tests cpp > policies.cpp
c++ -std=c++17 policies.cpp -L. -lruntime -o policies && ./policies
```

### Generated runtime for C++

```sh
danger plan executor.dg --emit-runtime > runtime.rs
rustc --edition=2021 -O --crate-type=staticlib runtime.rs
```

This mode emits source instead of JSON; use an all-listing executor, without
`--bind` or `--trace`. Pin the source and manifest alongside the `.dg` files.
Link the Rust library and use [danger_plan.h](listing-example/danger_plan.h).
To skip the Rust step, let danger compile it:

```sh
danger plan executor.dg --emit-runtime --emit staticlib -o libplan.a   # or --emit obj -o plan.o
cc host.c libplan.a -o host
```

This writes a freestanding object (as `danger build --functions` does, see
[Functions that C calls](cli.md#functions-that-c-calls)), `libplan.a.h` with
the same seven calls for C and C++ (the five that drive a plan, and the two of
[the cost monitor](#the-cost-claims-at-run-time)), and `libplan.a.exports`. Its only global
symbols are the seven calls. It has no std: the host defines
`void *danger_plan_alloc(size_t size, size_t align)` and
`void danger_plan_free(void *ptr, size_t size, size_t align)`, through which
alone it allocates, and it needs nothing else but `memcpy`, `memmove`,
`memset`, `memcmp`, `bcmp` and `strlen`. A broken invariant inside the machine, or an
allocation that returns NULL, traps (`brk` or `ud2`) instead of unwinding.
`--target x86_64` or `aarch64` picks the Linux target; aarch64 objects carry
BTI and PAC.
Open one handle per statement by value name (null means unknown). Serialize
handle calls on the coordinator. Drain `danger_plan_next` to `wait`, issuing
each returned request asynchronously; copy the returned string before the
next call. On **one** completion call `danger_plan_done`, then immediately
refill. For held plans `install ID` asks you to run that partition's install;
when finished call `danger_plan_release(handle, ID)` and refill, not `done`.
Only `end` is success. See `crates/dangerc/tests/plan_listing.rs` for a compiled driver.

For a pool, use `danger_plan_dispatch(handle, effects_only, submit, context)`
**instead of** `next`. Call with the host lock held, initially and after each
`done` or `release` before unlocking. Dispatch drains to `wait` or `end` before
calling `submit(context, event, held)` and refills after each callback. The
handle queues events in issue order. `held` is 1 only for a held partition
listing; ordinary requests and `install ID` notifications get 0. Use mode 0
normally. Inside a held worker, mode 1 lets you assist inline: it skips held
listings, leaving them queued for a mode 0 caller. Make sure that caller runs.

For caller-owned locks, query `danger_plan_run_inline(handle, id)` under the
lock before submitting a request. A 1 directs the host to run it on the caller
thread after unlocking; 0 uses normal transport. Only an active held listing
for a single partition in the original root reply gets 1, never its effects
or the last remaining partition of a larger reply. This does not change `held`.

Serialize all handle access with one host lock. `submit` enters locked and
may unlock but must reacquire the lock before returning. While it is active,
only `dispatch`, `done`, `release`, `cancel`, `status`, `run_inline` and `last_error` may
reenter the same handle, always under that lock. This includes completing the
current event inline and another thread cancelling while `submit` is unlocked.
The trace sink must never reenter, and may run on the cancelling thread.
Dispatch holds no handle borrow or queue iterator across `submit`; it checks
status again before taking another event. Each call uses its own callback and
context. The event string survives nested calls until that callback returns;
copy it for asynchronous use.
Never throw across the ABI or close until all calls and workers have returned.
Return 0 for acceptance, nonzero for rejection (do not complete rejected work).
Dispatch returns 0 on success (check status for end), -1 on error, cancellation
or rejection. Rejection fails a running handle and aborts its trace. Trace starts
and cancellation snapshots include issued work even if still buffered.

Before the first `next` or `dispatch`, optionally call `danger_plan_trace(handle, sid, sink, context)`
once. The synchronous `sink(context, line)` receives one borrowed, NUL-terminated
`danger.listing.v1` line without a newline. Copy it before returning. Registration
emits `begin`; `next` emits `acquire` immediately before a held partition's
`start`, or just `start` for ordinary work. `done` records the accepted reply.
`release` confirms the host finished INSTALL and emits `installed` then `release`.
The first `end` seals the trace. Do not reenter the handle or throw from the sink.
Treat a request as dispatched on `next`: cancel if submission or the effect fails.

`danger_plan_status` is 0 running, 1 ended, 2 cancelled or -1 failed. Null
handles and invalid host calls return null or -1, even with `panic=abort`:
validation returns errors rather than relying on unwinding. A running handle
retains its first failure in `danger_plan_last_error`; copy borrowed strings
before the next call. Terminal status is sticky. This does not protect against
invalid pointers, unterminated strings, concurrent calls, allocator failure or
internal compiler bugs. Supply live handles and NUL-terminated UTF-8 strings.

`danger_plan_cancel` stops admission and returns a borrowed space-separated
snapshot, e.g. `request:3 install:2 held:1 held:2`, sorted by ID within each
kind. Requests include rejected completions; installs are issued but not released;
held lanes overlap these sets. No outstanding work gives an empty string.
Cancellation is repeatable, including after failure, and preserves the first
error. Failure, cancellation or unfinished close sends `abort SID` exactly once
instead of `end`; keep aborted blocks out of successful replay. Stop or join
host work and release host resources yourself; do not submit late replies.
Close each live handle once with `danger_plan_close` (null is harmless).

The generated runtime embeds the checker's machine, not a second scheduling
implementation. Replay cannot detect unlogged effects, invented listings, timing gaps
between events or hidden serialization below dispatch. These plans model a
successful listing pass, not retry, snapshot eligibility, floor publication,
GC safety or the physical state of storage after a merge.

### The cost claims at run time

The runtime counts what each cost claim bounds. `danger_plan_count(handle, "s3.load")` is how many
requests of that resource the handle has started, which a claim's `work[s3.load]` counts. After each
start of a claimed resource, the count may not pass the claim's bound at what the listings so far
make `p`, `n` and the mode's unit (and `levels`), with the value's plan arguments; at the end each
count must be its claim's. The first that does not is kept: `danger_plan_over(handle)` names it, as
`gc_cost.work[s3.delete_batch]: 5 > 4`, or is null, and a runtime built with debug assertions
(`rustc -Cdebug-assertions=on`) panics there, naming it. A bound is worked out again only when a
count passes the last one, since bounds only grow as listings arrive. `danger plan --emit-runtime`
emits only a runtime whose claims the check proves, so a broken one means the runtime and the plan
differ, or the host drove the handle in a way the plan does not.
