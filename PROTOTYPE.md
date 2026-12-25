# The Danger prototype

`dangerc` (the `danger` command) implements the modeling half of [DESIGN.md](DESIGN.md). The
language it accepts is grammar v3, described in [docs/syntax-v3.md](docs/syntax-v3.md), whose
section [The prototype](docs/syntax-v3.md#the-prototype) lists what is implemented, what is
checked differently and the limits. This page covers the commands, how each construct is lowered,
and what the checker reports.

```
./danger test  examples/paxos.dg [--quick] [--list] [--json]    # every `expect` in the file
./danger check examples/paxos.dg [--variant NAME]... [--model NAME] [--spec NAME] [--fine]
               [--max-states N] [--no-liveness] [--no-symmetry] [--json]
./danger run   examples/paxos.dg [--variant NAME]... [--backend NAME] [--target aarch64]
./danger build examples/paxos.dg [--variant NAME]... [--backend NAME] [--target aarch64] [--output PATH]
./danger emit  examples/paxos.dg            # writes the generated Rust and prints the directory
scripts/verify.sh [--quick]                 # `danger test` on every example
scripts/backends.sh [--rounds N]            # every example on every back end, compared with rustc
```

The back ends are `rustc` (the default), `rattle`, `rattle-o3` and `llvm`. The
[backend guide](docs/backends.md) shows how to choose a build host. See the [CLI guide](docs/cli.md)
for Cargo, standalone Rust, and machine-readable test reports.

A `.dg` file is Rust plus Danger's items and statements. `rustc` type-checks and borrow-checks the
two Rust programs it becomes:

* **native:** each process is a function on an OS thread, and `aux` code is erased. It is one
  file, `NAME.rs` in the directory printed by `danger emit FILE.dg`, with `danger-rt`'s
  `native.rs` and `pid.rs` spliced in as
  the module `danger_rt`, so it needs no crate. A `variant` is `cfg!(feature = ..)`, which rustc
  sets with `--cfg` and Rattle with `--feature`.
* **model:** each process is a resumable state machine that the explorer in `danger-rt` steps.

An error rustc finds in either program is reported at the `.dg` line it came from. An error that
has no such line is shown as rustc prints it, with the path of the generated file.

Any Rust item passes through to both builds. A `struct` or `enum` gets `Clone, Debug, PartialEq,
Eq, Hash, PartialOrd, Ord` added to the derives it lists, plus `Default` unless it has one,
because model state must be hashable. `aux` state must be `Clone + Eq + Hash + Debug + Default`.
A `param` is a `const` in each build, with the model's value from the `model` block; a `variant`
is a `const bool` read from a cargo feature, so each list of variants is its own build.

## Lowering

| Construct | Native | Model |
|---|---|---|
| `load`, `store`, `swap`, `fetch`, `cas`, `cas_weak` | `std` atomics with the written ordering; `fetch +=` and `-=` check for overflow | one step each (N). An operation inside an expression is hoisted into a temporary that the step computes first. `cas_weak` may also fail spuriously, on an edge that owes no fairness. |
| `fence` | a `seqcst` fence | a step that does nothing else |
| `load S until \|v\| C` | spin, then `yield_now` | disabled until `C` holds of the value, then one step |
| `lock g = M [until C] { .. }` | a guard unlocks on every exit and notifies a condition variable only for mutexes with an `until` site | acquire is a step (R), disabled while held or while `C` is false; the unlock joins the step that holds it (L), including on `break`, `continue` and `return` |
| `receive { .. }` | take the oldest eligible message, using a shared queue unless delivery is private (below). The default timeout for an `else` arm is 20 ms | disabled until a message is eligible; one step per (sender, message) choice, plus the `else` arm. A receive whose arm bodies interleave is lowered arm by arm. |
| `send to T: M;` | queue and notify, or transfer locally (below) | appended to the step (L); `lossy` and `duplicating` receivers branch over 0, 1 or 2 copies |
| messages | one `__Message` enum holds every mailbox's type; `__addressed(Pid<M>, M)` makes `rustc` check that a send matches the receiver | the same |
| `machine` | the same as the `proc` it desugars to | the same; contracts and laws become assertions |
| `choose(lo..hi)`, `choose { .. }` | a pseudo-random value or branch | every value or branch |
| `aux { .. }`, `aux let`, `announce(e)` | erased | runs in the step; `announce` runs each observing monitor's handler |
| `start p[k];` | opens the process's gate | sets its started flag; starting it twice is an assertion failure |
| `spec` | absent | a separate model with one process per action, explored by `--spec NAME` |

### Keeping a private lock across iterations

For a range `0..N` with a literal or parameter bound and a single lock block
as its body, the compiler can keep the guard for the whole nonempty loop.
There must be one unindexed process using the mutex, no predicate waits on
it and no unwind mode or owner marked `may_panic`. Each iteration reborrows
the data in a fresh scope. The checker retains the original lock operations.

[Locks.antt](proofs/src/Locks.antt) proves that release and reacquisition by
the owner are enabled and restore the ownership map (`private_backedge_enabled`
and `reacquire_unchanged`). Updates to other locks commute. The compiler checks
the ownership restriction on the native syntax tree, independent of model sizes.

### Choosing a native mailbox

The native compiler checks the entire program for sends. If every send literally
names its own unindexed process, no other thread can put a message in that inbox.
A computed destination, including a reply address, disqualifies the whole program.
For an ordered, reliable, nonduplicating mailbox without timeouts or `defer`,
the compiler can then choose a private FIFO. An empty receive still blocks.
As with a shared inbox, exiting with queued messages leaves them undropped.

If every send immediately precedes a receive and every receive has such a send
in the same block, the inbox starts and ends each pair empty. The compiler passes
the message directly to the receive arms. It still checks the destination type,
binds the sender, evaluates guards and reports an unhandled message. Even for a
shared inbox, an ordinary receive without `defer` needs no clone to select the head.

When the direct message contains `vec![value; count]` of a primitive integer,
a release build can pass the integer once and skip allocating the vector.
The compiler checks the constructor and the single unguarded arm. Every
native use must copy a statically in-bounds element into an assignment or
arithmetic update. An escaping reference, a dynamic index or a possible
out-of-bounds read keeps the original code. Debug builds and model checking
still use the vector. [RepeatPayload.antt](proofs/src/RepeatPayload.antt)
proves `read_update` for an arbitrary continuation after each such read.
The proof concerns program values and assumes successful allocation.

For an ordered, reliable inbox without deferrals or timeouts, the process
is its only reader even when other processes can send. On x86-64 Linux,
if all mailboxes qualify for cross-thread FIFO delivery, the compiler uses
one unbounded standard channel per PID. A reader takes its endpoint once.
Both endpoints live until program exit so worker exit cannot disconnect the
channel. The `no_defer` proof below applies to the (sender, payload) pair.
This relies on the standard library implementing a blocking FIFO correctly.

For a finite producer whose entire body sends the loop index in a plain
enum constructor to one fixed FIFO, the compiler checks for other senders.
If one unindexed process is the only sender in the program, it publishes
just the first message. The receiver waits for that message and remembers
its sender. It reconstructs each remaining payload from the next index
and the constant upper bound. An empty range sends nothing. After the last
index, another receive waits on the empty queue as usual. Both threads
still run. The explorer still considers the individual sends.

This chooses the native schedule where all sends run consecutively.
[RangeInbox.antt](proofs/src/RangeInbox.antt) connects individual FIFO
appends to the sequence (`same_fifo`), proves the first and subsequent
receives (`first_and_cursor`, `cursor_step`), and covers the empty case
(`empty_blocks`) and the `u64` limit (`next_index`). It assumes a pure
constructor and a reliable FIFO with one reader.

With several possible senders the compiler keeps the shared queue.
It constructs up to 256 messages outside the mutex and publishes that
chunk under one lock. An empty queue swaps buffers with the producer.
Existing messages always precede the new chunk. The receiver can run
between chunks. This selects a native schedule with consecutive sends
within a chunk. Computed addresses, arbitrary calls and timeouts are
excluded. [PrivateInbox.antt](proofs/src/PrivateInbox.antt) proves the
queue identity `publish_chunk` for any prefix held by the reader.

On the shared queue path, the reader takes
the waiting FIFO prefix under the mutex and consumes it locally. New sends
append to the shared suffix. A sender targeting a known FIFO signals one
reader on the transition from empty to nonempty. On Apple Silicon macOS
it signals one reader unconditionally to skip the occupancy test. A computed destination keeps the
general notification path. A selective reader can sleep on a nonempty queue,
so it must keep the general path for every receive.

[PrivateInbox.antt](proofs/src/PrivateInbox.antt) proves the queue identities
`no_defer`, `direct` and `older_message_first`. The last explains why an older
pending message rules out direct transfer. For cross-thread delivery,
`append_behind_batch`, `refill_empty`, `batch_next` and `blocked_suffix_empty`
establish order, refill and the condition for sleeping. These are proofs of the abstract
operations. The compiler's eligibility analysis is covered by tests.
See the [native measurements](bench/native/README.md).

A step starts at an interleaving point and runs local code, `aux` code, sends and unlocks until
the next one: `(R | N) L*`. `danger check --fine` instead gives every send and unlock its own
transition. `danger test` requires the two modes to agree on every expectation. That agreement is
the prototype's empirical check of the reduction; the proof is `proofs/src/Reduction.antt`.

## Weak orderings

A program whose operations are all `seqcst` is explored as before. Otherwise the model also keeps
happens-before vector clocks for every location some operation accesses with a weaker ordering,
and the checker applies RC11's DRF-SC theorem: if no explored execution has a race involving a
non-`seqcst` access, the program is robust and the sequentially consistent verdict stands.
`docs/syntax-v3.md` gives the rules and what the test refuses that a full robustness check would
not. A location marked `#[model(havoc)]` is not tracked; its loads return any value ever stored
there.

## Rules the compiler enforces

The static rules are v3's: S1 for shared state, S4 for linear messages, S6 for levels, S7 for
`aux` code, the contextual-word rules for each form, and the ordering rules (no `release` load, no
`acquire` store, no `release` or `acqrel` cas failure). v2's forms are rejected with the v3
spelling in the message. Each rule has a test in `crates/dangerc/src/tests.rs`, and the
checker's verdicts have fixtures in `crates/dangerc/tests/fixtures/`.

## What the checker reports

The local checker explores reachable states in breadth-first order. It compares full states
on a hash match and can [page older records to disk](docs/explorer.md#local-state-storage).
Replaying the recorded choices gives a shortest path to a safety violation. A `model`
block's `constraint`s bound the search. A state that breaks a constraint is checked and
left unexpanded, and a pass counts those states. A run reports one of:

* **Safety violations:**
  * `INVARIANT VIOLATED`;
  * `TRANSITION VIOLATED`;
  * `REFINEMENT VIOLATED`;
  * `ASSERTION FAILED`. This includes any panic in the step (overflow, indexing, `unwrap`), an
    unhandled message, a failed contract or law, and a failed monitor assertion. A panic
    inside a predicate names the predicate.
* **`DEADLOCK`:** no process can move, and either some non-daemon process is unfinished or some
  process waits on a lock.
* **`LEAK`:** no process can move, it is not a deadlock, and a linear message is still queued.
* **`NOT ROBUST`:** the run is refused because a race involves a non-`seqcst` access. Both
  accesses and the trace to the second are printed.
* **`VACUOUS`:** nothing failed, but the model has no process or a `leads_to` never triggered,
  so the run tested nothing there.
* **`LIVENESS VIOLATED`:** shown either as a lasso (a prefix, then a cycle that repeats forever),
  or as a state where the system may stop because no process with fairness can move. `eventually
  always P` fails on a fair cycle that leaves `P`.

The fairness assumptions are printed with every run: weak per process (unless `unfair`), strong
for each `fair strong` item, strong for receiving from each sender, and per action in a spec.

Every trace step names the process, the source statement it moved from and to, and every
variable that changed.

### Polling on x86-64 and ARM64

For loops made entirely of two or more atomic loads paired with conditional
exits, x86-64 issues two spin hints on each of the first four misses. Later
retries issue seven hints, giving a remote writer more time to acquire the
cache line. ARM64 issues a single spin hint per unsuccessful pass. A successful
check exits immediately. Ordinary single-load loops keep their tight poll.
Every load retains its original ordering.

[Stuttering.antt](proofs/src/Stuttering.antt) proves `backoff_preserves_poll`
for any exit outcomes and finite delay chosen by a private retry counter,
assuming each hint leaves program state unchanged. Scheduling and elapsed time
can change. Disassembly of the rustc-built workers shows `pause` on x86-64
Linux and `isb` on Apple silicon after the last conditional exit.

### A single reusable slot

A native release build can carry the ready flag and payload in a single
sequentially consistent atomic. The compiler requires two unindexed workers,
one writer of a half-open unsigned range and one reader. The writer must
wait for an empty slot before storing the range element and publishing it.
The reader must wait for publication and load the payload before it clears
the flag. Other processes and items may exist as long as none of them names
the flag or the payload. Additional accesses to either word, weak orderings
or an unsupported iterator keep the original code. Debug builds, the model
checker and an explicitly selected publish-before-write branch retain the
separate flag and payload.

On x86-64 the packed slot polls directly for its first 64 misses, then
executes four spin hints per retry. Successful probes bypass the hints.
The same `backoff_preserves_poll` lemma applies with a single exit.

Zero denotes empty. A published word holds the range element plus one.
[SingleSlot.antt](proofs/src/SingleSlot.antt) proves `encoding_fits` for a
representable exclusive endpoint and `every_observation_matches` for finite
sequences of probes, publications and acknowledgements. The earlier hidden
payload write is unobservable while the flag is down. Only the reader can
acknowledge, so a successful probe also supplies a stable payload. The
source analysis that establishes these preconditions is tested separately.

When both workers traverse the same typed range and the reader only updates
local unsigned integers, the reader already knows the next value. A nonempty
range needs just the first publication. The reader waits for it, runs the
original updates with its own indices and clears the cell once. Empty ranges
do nothing. The sender has no later work and no third process can observe the
omitted acknowledgements. Different endpoints, calls or early exits prevent
this optimization. The checker still explores the original protocol.

In [SingleSlot.antt](proofs/src/SingleSlot.antt), `same_reader` proves that
each successful exchange supplies the matching index to any total reader
update. `one_publication` proves equality of the final reader state and
empty packed cell, including a zero-length transfer. The proof concerns
completed transfers. It makes no assumption about how long a thread waits.

### Unobserved increments

A finite `for` or `while` loop whose body only updates counters and ignores
the results can run without interruption, because the source allows that
schedule. A release build replaces it with one atomic operation per counter.
The operation keeps its written ordering. `+=` and `-=` scale the step by the
number of iterations with wrapping arithmetic, and `&=` and `|=` apply once.
The step can be any integer expression over literals, params and typed locals
that the loop leaves unchanged. An empty loop touches no counter. The loop can
be anywhere in a process, and other processes can be of any kind.

[flow.rs](crates/dangerc/src/flow.rs) computes which shared words are observed
under each selection of variants. A word is observed when some operation uses
its value. It is awaited when such an operation repeats or waits, since a
process may then be looking for a particular count. The source loop remains in
these cases:

* a counter is awaited;
* two counters are updated and more than one is observed, because one becomes
  complete before the other starts;
* two counters are updated, the program has weak orderings and an unobserved
  counter is not `relaxed`, because moving its synchronization could show;
* a result is used, the body does anything else, or the operation is `^=`.

Debug builds and the model retain each step, including overflow checks.

[Stuttering.antt](proofs/src/Stuttering.antt) proves `expand_batch` for one
counter under the zero and successor laws for wrapping addition, and
`split_loop`, that two counters reach the same pair when one finishes first.
The conditions on observation are compiler code covered by tests.

### Closed scalar folds

The native emitter considers a `let` whose value is a call to a Rust function
without attributes, with a u64 argument and result. The argument depends only on
constants and the process index, whose bounds are literals or params. The call can
be anywhere in a process, and the program can hold any other items and processes.
All folds share one work budget.
It recognizes a scalar accumulator initialized from that argument, one
zero-based range with a literal u64 parameter as its bound, and a final
integer expression. The evaluator supports checked unsigned arithmetic,
explicit wrapping methods and bitwise operators. Unsupported syntax, checked
overflow, division by zero or exceeding the work budget retains the call.
It interprets the arithmetic without running user code. The worker evaluates
the argument once and matches it against computed inputs. An unmatched input
calls the original function. Shared operations remain in the worker.

[Stuttering.antt](proofs/src/Stuttering.antt) proves `fold_agrees` by
induction assuming each scalar step agrees. Recognition and evaluation of
Rust expressions remain trusted compiler code, covered by differential tests.
The model uses the original function with its own bounds.

### Code licensed by a proof

`danger build FILE.dg --release --prove` proves every invariant by Z3
induction and then compiles. The build fails if the proof does. A proved
comparison of an integer word with a constant, such as `at < 8`, becomes a
fact about each value that a load, swap or fetch of that word returns. LLVM
can then drop a bounds check on `table[at as usize]`. Debug builds keep the
ordinary checks, and a build without `--prove` uses no facts.

[facts.rs](crates/dangerc/src/facts.rs) decides what a proof licenses:

* The proof runs for the source and the variants being built. A file whose
  `model` block changes a param or adds a constraint is refused, and so is one
  with model-only or native-only code, because the proof would cover another
  program.
* Bounded exploration never licenses code.
* Overflow must wrap in the proof as it does in a release build. Facts come
  only from the induction that models this.
* A program with weak orderings supplies no facts.

A wrong fact is undefined behavior in the release binary, so the trusted base
of such a build includes Z3 and the lowering to it. An optimization that needs
another kind of fact, such as exclusivity or a single writer, adds a query to
`Facts` that reads the proved conjuncts. The emitter keeps the source operation
when a query has no answer.

### Independent work claimed at runtime

A release worker can claim eight keys and evaluate the same integer fold
for all eight in one loop. Each position has its own accumulator. The
compiler retains every fetch-add with its ordering, including the claim that
ends the loop. A partial final group calls the scalar helper.
The keys need not be consecutive. Private results are applied to local
variables in claim order.

The current pass recognizes a fetch of a constant step on a u64 counter
followed by an upper-bound exit, then local u64 updates using a single pure helper.
It requires an unconditional call, at least 256 fold steps and no unwind
mode. It rejects additional shared effects, arbitrary function calls and
potentially zero divisors. Arithmetic uses release wrapping semantics.
Debug builds and the explorer keep the original loop.

[Stuttering.antt](proofs/src/Stuttering.antt) proves `lane_agrees` for
independent total transitions, for any number of steps and any index.
This establishes the arithmetic result for each key. It assumes purity
and independence. The compiler checks eligibility and retains the order
of atomic operations. The proof does not certify the parser or hardware
throughput. A separate scalar differential test exercises two full groups
and a tail of three, including the final ticket value.
