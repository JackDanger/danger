# The explorer on Rattle's interpreter

F3 in [rattle-fork.md](rattle-fork.md) builds Danger's model checker from the fork's MIR
interpreter. This document says what the first version does, how its semantics compares with the
prototype's `crates/danger-rt/src/check.rs`, what it assumes without proof, and what it measured.

## What it is

`rattle interpret --explore` explores every run of a crate's `main` breadth first and reports the
first that fails. The code is in the fork's `compiler/interpreter/src/explore.rt`, with the hash in
`src/machine/canon.rt`. The interpreter's README, "Exploring every run", has the options.

- **Verdicts:** `RESULT: PASS`, `FAIL` or `INCOMPLETE`, as `danger check` prints them. A `PASS`
  or `INCOMPLETE` lists every bound in force: `--sequential`, `--opaque`, `--preemptions`, a
  clock the program read, the 16 newest writes an atomic read can find, and what isn't modelled
  (spurious futex wakes, spurious weak compare-exchange failures, heap use after free).
- **Failures:** an assertion or other panic, a fault (a data race, a use of a freed stack block or
  mapping, an overflow in a debug build), a deadlock, a thread still waiting with no timeout when
  the run ends, an exit status other than 0, or an invariant that is false, judged after every
  step and on the state a run ends in.
- **Not a failure without `--model-heap`:** a use of a freed heap object. The heap is the
  program's own allocator over mapped pages, so the interpreter sees pages, not objects; a freed
  object inside a live page reads as the allocator left it. With `--model-heap` each object is a
  block, and such a use is a fault.
- **Counterexamples:** each step's thread and where it went, and the choice vector that reaches
  the failure. The explorer replays the vector on a fresh machine and says
  `REPLAY NOT FAITHFUL` unless the replay ends in the same failure with no pick out of range.
  `--replay a,b,c` runs one script, judging the initial state and every step.
  Store a long comma-separated list on the interpreter host and use
  `--replay @FILE`. A successful script reports `REPLAYED` without a search
  verdict. A reproduced failure reports `FAIL`. An invalid choice or unused
  suffix reports `REPLAY DIVERGED` and `INCOMPLETE`. Replay checks safety
  along one run. It does not check liveness or refinement.
  [ReplayVisit.antt](../proofs/src/ReplayVisit.antt) shows that a single
  traversal observes the invariant at every prefix and retains the first
  violation. This assumes deterministic replay and isolated predicate
  evaluation. The interpreter moves the script out before copying the
  world for the predicate and restores that world after evaluation.
- **Invariants, for now:** an assertion in the program, or `--invariant PATH`, a function that
  returns `bool` and takes nothing or a reference to the static that `--state PATH` names. It runs
  on a thread of its own after every step, reads the latest write of each atomic and records no
  access. This lasts until F3's fourth change compiles Danger's predicates to functions over a
  generated view of the state.

## The four changes

1. **Enumerated choices by replay.** `Choices` replays a script of picks and records how many
   options each had; the explorer enumerates a step's picks depth first, as the prototype's
   `Oracle` does. The choices are the thread to step, the write an atomic read finds, the waiter a
   futex wake takes (indexed in thread order, which the key also uses), whether a sleeper's
   timeout fires, and whether a new mapping reuses the address unmapped last or a fresh one. A
   fresh mapping goes just below the lowest live one, and unmapping the lowest raises that mark
   again, as Linux places them: the heap relies on it to get 2 MB-aligned segments without
   mapping twice, and random fresh addresses made each step run 2.5 times as many statements. A
   stack block always gets a fresh address under a script, and a heap object the address its
   allocator gives it, so heap reuse is that allocator's policy and no other's.
2. **Canonical state keys.** State equality compares a complete word sequence.
   Each static has a kind, owner and item number. Other blocks use the allocating
   thread and its lowest free slot. A pointer into a live block uses its name and
   offset. The key stores memory as a sorted list of block IDs, including repeated
   values. Each ID names one exact sequence of words. A hash match alone cannot
   eliminate a state. See [component storage](#mir-component-storage).
3. **Coarse interleaving with `--fine`.** A step runs one thread to its next visible operation: an
   atomic access, a fence, a futex wait or wake, or a spawn. `--fine` also ends a step at every
   plain access after the first spawn. A call into `std::danger` (a mailbox's send or receive, a
   `lock` block, a gate) is one visible operation: the step ends where the call starts, and the next
   runs the whole call, the locks and futexes inside it folded in, unless it blocks. `aux` code behind an
   unlock starts a step too, and so does a change of a local that a claim reads, since another process
   may take the lock first. In a Danger model `--fine`
   ends no step at a plain access, which would part `aux` code from the operation before it.
4. **Predicates as MIR functions:** the interim form above.

**Bounding the runtime.** A native program's state space includes its runtime: every atomic in the
allocator, in `Arc`'s counts and in thread spawn and join is an interleaving point with a choice of
message age. Three options keep that in reach:
- `--opaque heap,global,alloc,std::sync::arc` takes those crates' operations as part of the step
  around them: an operation is folded when the thread's innermost function outside `core`
  belongs to one of them. A `Drop` or closure that such a crate calls back is then the innermost
  function, so its operations stay visible.
- `--preemptions N` explores only runs that switch away from a thread that could have gone on at
  most N times, as CHESS does. Under it the key includes the last thread to step. A state reached
  again with fewer preemptions becomes a new node under its new parent, so the nodes already
  under the old one keep the path their picks were made on. A search that left anything out ends
  `INCOMPLETE`, never `PASS`.
- `--depth-first` expands the newest state first.

**Restoring states.** A state keeps its canonical key, its parent and the picks of the
step from it. A state waiting to be expanded keeps the snapshot it was reached in, up to
`--waiting` of them (8,192 by default); past that, the explorer restores the nearest ancestor that
a cache of 64 snapshots holds and replays the steps from there. The first state, and the first
where the threads' runs part, stay pinned. A snapshot shares every unwritten block with the machine it was
taken from, and all snapshots share one table of types and the program's MIR. `--by-replay`
replays every state from the start on a fresh machine, which checks the cache.

## Against the prototype

| | `check.rs` | the explorer |
|---|---|---|
| Search | breadth first, equality after hashing | breadth first or depth first, canonical key equality |
| Counterexamples | replay of the parent chain's choices | the same |
| Steps | `(R\|N) L*`: an unlock folds into the step before it, and so do a send and the code behind an unlock where [nobody can tell](syntax.md#when-claims-are-judged) | `N* V`: plain work folds into the step that ends at a visible operation |
| `--fine` | sends and unlocks get their own transitions | the same in a model; elsewhere plain accesses get their own transitions |
| Weak memory | release/acquire views per location | the interpreter's: message ages chosen per atomic read, `SeqCst` through a fenced view |
| Races | a robustness check (`Races.antt`) | the interpreter's happens-before race detector, a fault |
| Fairness, liveness | weak per process, strong per mailbox sender; `~>` and `eventually always` | weak per thread, `--fair` naming the fair procs; strong per mailbox sender, and per thread for procs `--strong` names; `--leads-to` and `--eventually-always` |
| Refinement | `map`, `init`, `next` on every edge | the same, on every explored step, with images compared by their bytes |
| Process names | `NAME[k]` | a thread whose outermost function is `proc_NAME` is `NAME[k]`, `k` counting that proc's threads in spawn order |

The step forms differ because native MIR has no proven left movers. A futex wake is not one, and a
release store is not one under the interpreter's memory model, so the explorer cannot fold them
forward as the prototype folds sends and unlocks. Its steps instead end at the operations that
another thread can see, which is the reduction of CHESS and of dynamic partial-order reduction's
visible operations.

## Local verdicts

- **A pass inside bounds.** A state that breaks a `constraint` is checked and not searched past.
  When that happens, the checker prints how many states it happened to, and the pass claims only
  the states inside the constraints. Widen the constraint to search further.
- **`VACUOUS`.** Nothing failed, but the model has no process, or a `leads_to` never saw its
  trigger. A family written with `for p in ..` counts as triggered if any member was. Fix the
  trigger, or bound the model so that it can happen.
- **A predicate that panics.** An index out of range or an overflow in an `invariant`,
  `transition`, `constraint`, refinement or liveness property is a failure. It names the
  predicate and prints the trace to the state it was asked about. `--trace` does not catch these.
- **`NOT ROBUST` with a hint.** If every weak access is acquire, release or acqrel, the refusal
  suggests `--explorer mir`, which runs those orderings.

## Interchangeable processes

The local checker keeps one state for all those that differ only in which process of an indexed
set did what. It prints the sets it treats this way. `--no-symmetry` turns this off.

`proc p[i in 0..N]` qualifies when no process can learn its own index:

- `i` is used only as `ARR[i]`, or in the message of `log!`, `assert!` and `panic!`.
- `ARR` is a shared array or an indexed `aux`, and no other process mentions it.
- `me` is unused, and the model has no messages, monitors, dormant processes, arrays of
  locks or weak orderings.
- No `constraint` mentions the processes or their arrays.
- Swapping two of the processes leaves the initial state unchanged. The checker tests this.

Invariants, transitions and refinements may name single processes, as in `!(inside[0] &&
inside[1])`. The checker asks those about every relabeling of each state. Counterexamples are
real runs: the checker relabels the trace, replays it and confirms the failure.

A run that checks liveness is not reduced, because fairness is a promise to each process and a
merged state no longer says which one moved. Add `--no-liveness` to use the reduction for safety.

## Local state storage

The local checker appends one record per first discovery. Its position is
both the state number and the position in breadth-first order. The search
consumes these positions in sequence and generates one successor at a time.
Constraints suppress expansion without deleting a position. Each record
identifies the parent, process and ordinal of the nondeterministic choice
path. The checker reconstructs evicted states from those steps. As with
trace replay, a step must depend only on its state and oracle choices.

The local checker visits `choose(lo..hi)` in increasing order. When the
range is wider than `usize::MAX`, it first chooses between adjacent halves
and repeats until the remaining width fits a single choice. The search
can still be large. Use `--max-states` to limit distinct states.

A blocked or finished attempt stops only that choice path. For example,
one value of a havoc load can block a `load .. until` while a later value
lets the process move. The checker tries each path from the same state.
Only moves add edges, but replay counts every attempt. In
[LocalOracle.antt](../proofs/src/LocalOracle.antt), `sibling_survives` and
`replay_leaf` show that this rule preserves every move in a finite sequence
of attempts and recovers it at its original index.

Each local step also has a separate budget of 1,000,000 local transitions.
Exceeding it reports `INCOMPLETE` with a null JSON verdict, even when a
test expects an assertion. Check for a long loop between interleaving
points. [LocalOracle.antt](../proofs/src/LocalOracle.antt) proves that
splitting preserves the ordered choices and that exhausting the step
budget yields no verdict.

When every type in a model's state has a fixed word form (integers, `bool`, `char`, arrays,
tuples, `Vec`, `Option`, `Box`, `BTreeSet`, messages, and the program's own structs, enums and aliases
of those), the generated program also writes each state as a row of 64-bit words, most of them packed
into a byte each (`check/rows.rs`), and keeps it in a tree (`check/tree.rs`). A row is cut into 4-word
leaves under a tree whose nodes have four children (the root of some has two), which grows wider when a state's row outgrows it. Equal leaves and
equal nodes are stored once, so two states are equal exactly when their roots are, and a step that
changes a few words adds a few nodes. The fingerprint is a sum over the leaves that are not all zeros, so a step's is the
parent's with its changed leaves taken out and put back. The number of the state that has each root, one
word for each node, answers "seen before?" without the discovery log, and a state to expand is read back from its root instead
of replayed. The log then keeps only each state's parent, process and choice, every full chunk of them packed
into the bits that it needs (`check/bits.rs`), 1 to 3 bytes a state in all, and the tree keeps its leaves and nodes in 1 MiB chunks and its tables in 64 parts, so nothing
asks for twice its size at once. Nodes are shared only where the words
below them change together. So once a search has 131,072 states, a thread learns from the first 65,536 which
order of a row's words, or of the bytes of a row of up to 8 words, makes for the fewest nodes (`check/order.rs`), and if that saves enough, the search goes
on with a tree in that order, which it first fills with every state so far. Steps that were out with the old
tree get their roots in the new one. The order only says where in the tree a word lies: states, their numbers,
counts and traces are the same. If the tree runs out of room, the log gets each state's
fingerprints back from its tree and the search goes on as below. Threads (`DANGER_CHECK_THREADS`, one per core by default) work
ahead of the search, on up to 256 states each (`check/flow.rs`). They step them, cut the rows and check the
invariants, transitions and refinements, and add each step's row to the tree, whose tables they share
without a lock. A node's number depends on which thread came first, but a state's does not: the search thread
decides each step in breadth-first order, and expands states itself when the next is not ready, so state numbers, counts and traces are the same for any number of threads.
A spec's action makes all of its steps at once (`Model::steps`), so the
threads take them from one call instead of one call each. A state with more than 4,096 steps goes on in this thread, so a search still stops at its bound or
first failure inside one wide `choose`. `DANGER_STATE_MEMORY_MB` gives the tree half of its budget, as
long as the machine has room too. `DANGER_STATE_ROWS=0`, or a tree that runs out of room, turns it off
and the checker replays as below, in one thread.

A hash selects a bucket. For every matching fingerprint, the checker
compares the full state with `Eq`, reconstructing it if necessary. A
collision costs another comparison. Models must obey Rust's `Hash` and
`Eq` contract. The memory index grows until the first spill. Then bucket
links become immutable and the oldest blocks go to a temporary file.
Each bucket keeps three bits per hash in a shared 64-bit mask. A
missing bit rules out a match before any disk read. Set bits alone
never qualify a state as visited.
Each file record uses 41 bytes. The two most recent blocks stay in RAM
alongside the bucket heads and a cache of recent states. When both are
full and nothing has spilled, the blocks double if the machine has room,
as `memory.rs` decides. A record's number never changes.

When an unexpanded state would leave that cache, generated programs
start sharing repeated values across snapshots. Each row stores the
dictionary indexes of the globals, each process's locals, and the
ordered mailboxes. Dictionary lookups use full equality. A search can
compare a candidate directly with those values. The 16-bit indexes
are private to the cache. If a dictionary fills, the checker drops
the cache and falls back to replay. State numbers remain host-sized.
If the breadth-first queue outgrows the packed ring, or if a transition
revisits an evicted row, the checker starts saving batches of rows before
overwriting them. An evicted row can be read
directly by state number. Rows refer to the same immutable dictionaries.
This second temporary file counts toward `DANGER_STATE_DISK_MB` and
the free-space reserve. The checker can discard it to make room for
the discovery log. A missing, short or unreadable row costs a replay.
Failure to read the discovery log stops the search without a verdict.
Distant back edges can still make replay expensive. Liveness requires
additional memory for the graph.

[StateHistory.antt](../proofs/src/StateHistory.antt) checks that a
prefix split preserves lookup (`split_lookup`), that moving a batch from the ring to the archive
preserves every lookup (`archive_lookup`), that deterministic
replay composes (`resume`), and that bucket lookup skips unequal
states (`collision_skipped`, `hit_is_equal`). The bit filter preserves every inserted bit
(`inserted_bit_stays`). Component lists round-trip in order and equal
rows imply equal lists while dictionary bindings remain stable
(`restored`, `same_row`). These statements assume
faithful storage and a correct equality test. They do not verify the
operating system or the model's Rust implementations.

## Liveness storage

For `leads_to` and `eventually always`, the local checker records one bit per
predicate per state and stores transitions in discovery order. A transition
retains its target, process, mailbox sender and spurious flag. Consecutive
states with identical lists share one row. An otherwise unused target code
means the next discovery number. A chain can therefore share one row for
every 2,048 states. State numbers and edge counts still use the host width.

The checker writes batches of complete pages to a private file once their
size reaches half the snapshot allowance. In this case the graph file and
the discovery log share the same free-space reserve and disk limit. An
error writing or reading a required page stops verification. The page
index, current page, eight cached pages and cycle search still use RAM.
Very large branching factors or strongly connected graphs can exhaust it.

For each non-spurious transition to an earlier or equal state number,
the checker records the interval from target through source. It merges
overlapping intervals and neighbors that share a page. A cycle through
state `s` must have an edge from `s` or higher to `s` or lower, so every
vertex of the cycle lies in the recorded intervals. A gap between
intervals cannot be crossed backwards. Each interval can therefore be
searched separately, reusing space for the largest interval seen.

The checker tests the goal anywhere a fair behavior could stop or
stutter forever. If these tests pass, `eventually always` needs no
cycle search when the goal holds throughout the intervals.

For `leads_to`, it suffices for each backward or self transition eligible
on a cycle to touch the goal at an endpoint or return across an
unavoidable goal. To detect the second case, the checker tracks the
largest target of all non-spurious forward steps. When expansion reaches
state `g` and that target is at most `g`, no earlier state can step
past `g` without visiting it. If a goal holds there, the checker remembers
`g` as the latest cut for that goal. A return to a state below the cut
can only reach its source again by visiting the goal. This covers a
counter that must revisit its midpoint on every lap. It takes constant
extra space per property and avoids allocating cycle search tables
when all returns are covered and all fair stopping points meet the goal.

Otherwise the checker computes the closure of unsatisfied triggers
through states where the goal is false. The pending set uses one bit
per state. Triggers are scanned in order, so only later discoveries
enter the queue. A failing check can rerun that traversal to build the
predecessor list for its counterexample. The finite prefix may include
spurious steps. In the recurrent part, a spurious step can neither
supply a strong action nor eliminate a state for offering one.
Removing states cannot merge components, so strongly fair subcycles
can be sought together after each round of pruning.

The [liveness proofs](../proofs/src/LivePages.antt) cover the next-state
marker, repeated row lookup, forward graphs (`no_bad_lasso`),
intervals (`no_bad_recurrence`), gaps (`path_above_cut`), the endpoint
test (`no_avoiding_loop`) and pruning (`same_old_component`).
[LiveCuts.antt](../proofs/src/LiveCuts.antt) proves that the forward
target bound identifies a cut (`cut_at_row`) and that covered returns
preclude a cycle avoiding the goal (`no_avoiding_cycle`). These proofs
assume the finite lasso characterization, faithful storage and correct
classification of fair stopping points. Tests compare the cut and
component checks against transitive closure on all three-state graphs
and subsets.

## MIR liveness and fair loops

The MIR checker keeps its liveness graph in memory. It checks places
where a run can stop before looking for loops. A loop needs a fresh
edge to an earlier or equal state number. Without one, the checker
skips the cycle search. Otherwise it uses an explicit stack and visits
one cyclic component at a time. States retained after strong fairness
pruning share the next pass. The search reuses its stacks and visits
only those states again.

A stale read can occur on the way to a loop. Inside a loop it can
neither satisfy a strong action nor cause a state to be removed for
offering that action. For each weakly fair thread, the reported loop
includes a step of the thread or visits a state where it cannot move.
The entry itself can witness this. The loop also takes every strongly
fair action offered in the selected component.

[MirFairness.antt](../proofs/src/MirFairness.antt) proves that a fair
loop survives the fresh-offer pruning rule and that extending the walk
preserves a thread's witness. [LivePages.antt](../proofs/src/LivePages.antt)
proves the forward-edge shortcut and that pruning cannot join components.
These arguments assume the graph and the paths reconstructed from it
faithfully represent the recorded steps.

From `rattle/rattle`, run
`compiler/interpreter/explore/verify-liveness.sh build/fast/rattle`.
It compiles the graph checker with Rattle, compares all three-state
graphs and subsets with transitive closure, checks the reported picks
for weak and strong fairness, and exercises a million-state acyclic graph.

On Linux, run `scripts/verify-mir-liveness.sh` from the repository root
to exercise the full MIR interpreter. It builds a chain of 210,003
atomic stores and checks both liveness properties with no state limit,
at the measured state count and one state short. The last run must
report `INCOMPLETE` and show a schedule without claiming a counterexample.
Set `RATTLE` and `RATTLE_SOURCES` to use a matching compiler and library
from another checkout.

## MIR component storage

Two machines can reach the same normalized state with different allocation
orders, type handles and clock counters. The explorer interns each distinct
structural component once per search. The key for a state contains the
IDs for its frames, memory and access history, plus thread and platform
information. The hash maps compare complete sequences, including their
lengths. The memory key has two fields. One holds the sorted keys of the
declared read-only statics. The other sorts the keys of every remaining
block across all dynamic partitions. Both fields retain multiplicity. Accesses
replicated across history lines are sorted and deduplicated. Atomic write
messages retain their order. Each wake carries both the address and its view.

What no later step can tell apart stays out of the key:

- **A dead local.** `denotation/live.rt` finds the locals that a frame may read before it writes
  them again. Its matches name every form of MIR, so a new form does not compile until it says
  what it reads. Where a panic can unwind, a call may leave its destination as it was, so the
  destination counts as read.
- **The library's own accesses.** The code of a mailbox, lock or gate is trusted, so its accesses
  are not recorded, and only the newest of its messages is kept. So it is for the main thread and
  for a thread that is starting or ending.
- **What `log!` prints.** A model build does not run a `log!`, so the lock of the standard output
  does not order the threads that print.
- **A thread's accesses to its own stack**, which cannot race before another thread touches the
  block, and **the order of `SeqCst` operations**, each of which finds the latest message.

The last holds only for some programs. `skips_own` turns it on for the first search. A thread that
touches another's stack, an atomic operation that is not `SeqCst`, or a word that some run touches
by an atomic operation and some run by a plain access sets `has_crossed`. Then the program is
explored again with every access recorded. A failure found before that stands, since it is a real
run. The words are collected over the whole search, not in a state, so merging states loses none.

A lowered model's `main` starts its processes, waits for each to end and then exits. No claim sees
how far it has come, so where it can go on to the next wait, the search takes that step alone.

Valid function and table pointers carry their target's structural key.
Separate labels record address equality across symbol occurrences, in
frame, read-only block, remaining block and history order. Two copies of one pointer share a
label. A second pointer to the same target at a different address has its
own label. This assumes that raw numeric addresses of symbols are opaque.

[MIR component proofs](../proofs/src/MirKeys.antt) show that the next ID
retrieves the newly appended row (`fresh`), that appending rows preserves
earlier lookups (`stable`), and that using the same ID across snapshots
gives equal components (`same_code`). The label relation preserves address
equality among recorded occurrences in both directions (`alias_kept` and
`aliases_reflect`) when each label retrieves its introducing address.
This assumes a dictionary that
compares rows by equality. It covers the representation of normalized
components. Correct normalization of machine states is a separate obligation.

The memory split preserves every block lookup (`split_restores`).
An equal pair of partition lookups determines the original lookup
(`same_memory`). These statements assume faithful routing of each
initialized block. Part zero shares the program's read-only statics.
Taking a snapshot and changing a dynamic block leaves that part
untouched. The explorer reuses its entire key only for the same shared
allocation, with permanent pointer targets. Copying a part to expose
an address gives it a new allocation identity. A weak reference guards
against address reuse. Cached symbol addresses are appended before
labeling all occurrences together.

Memory and history use sequences of interned 64-word segments. The last
segment keeps its actual length (`segments_restore`). Transient encoding
space is recycled after each candidate. Only the final key words enter the
visited table. Pass `-- --count-statements` to see retained key and component
word counts alongside the function profile. These counts exclude map and
allocator overhead.

The dictionary, full keys, traversal records and liveness graph stay in RAM.
Only the caches indexed by allocation addresses and type handles can be
discarded. `--waiting` controls queued machine snapshots. `--by-replay`
reconstructs machines without snapshots, leaving the same state keys in use.
`scripts/verify-mir-keys.sh` compares the two paths and checks explicit limits.
Add `--full-replay` for the full counter instead of just the small liveness model.

## Proof obligations

Except where a proof is named, none of these is proved yet. Each is stated so that a proof in
`proofs/` can discharge it.

- **The step reduction.** For a program without data races, every state that an interleaving of
  single statements reaches agrees, on everything an invariant or a later visible operation can
  read, with a state reached by an interleaving of `N* V` steps. The argument is
  `Reduction.antt`'s with plain accesses as both movers; what is missing is that a plain access by
  one thread commutes with any step of another when no race is reported, and that the explorer
  reports every race in some explored run. `Races.antt` covers a detector with fewer edges, not
  this one. `--fine` is the cross-check.
- **Partial steps.** Invariants are judged only at step boundaries, as in the prototype.
- **Block names.** Live blocks need distinct names. Slot names retain the
  complete thread and slot numbers. A separate tag distinguishes fixed names.
  Distinct slot assignments can split otherwise equivalent states.
- **Addresses a compare-exchange sees.** The key records exposed and mapped
  addresses, the next mapping boundary and last unmapped address. A stale
  pointer falling inside a live block uses that block and offset with a
  separate tag. Other stale pointers keep their addresses after an unmap.
  Before any unmap the key distinguishes equality classes of stale addresses
  in order of first use. This relies on fresh stack allocations and on
  unexposed addresses being opaque. Pointer arithmetic on dangling values,
  casts to integers and future allocator choices remain obligations.
- **Time and input.** The key includes the length of remaining input (a
  suffix of the same stream) and remaining time on deadlines. It omits
  the absolute clock and generator state. Dependence on either can invalidate
  a merge. A verdict lists clock reads among its bounds.
- **Output streams.** Two states that differ only in what was printed are merged.
- **Scripted runs differ from seeded ones.** With a script, a futex wait never wakes spuriously,
  and a step runs a thread until its next visible operation instead of for a random length. MIR
  has one compare-exchange, so a weak one never fails spuriously either. A program correct only
  because neither happens is outside what a `PASS` covers, and the verdict says so.
- **Refinement over coarse steps.** `--refines` checks each explored step, and a coarse step may
  hold several of the program's operations. If `MAP` reads only memory that visible operations
  change, a step makes at most one abstract change, since it ends at its one visible operation.
  `--opaque` and a `std::danger` call fold several visible operations into one step, so a step
  there can make two abstract changes and fail `NEXT` although each is a spec step. The model
  lowering must map a folded call to one spec step, or the check must allow `NEXT*`. Comparing
  images by bytes is sound when `MAP` gives plain data whose equal values have equal bytes, which
  fails for a type with padding or a float NaN.
- **`--model-heap`.** Taking the heap's entry points over is sound for a program that uses the
  heap only through them and relies on nothing but their contracts: a fresh, aligned, uninitialized
  (or zeroed) block of the size asked, its bytes kept by `reallocate` up to the smaller size, and
  nothing of a freed block. Under a script each object gets a fresh address, so a bug that needs
  the allocator to reuse an address, such as an ABA on a recycled node, is not explored; nor is a
  bug in the heap itself. A use of a freed object faults, as the real heap cannot show.
- **`--opaque`.** Folding an opaque crate's visible operations into the step around them is
  sound when each call into the crate, from entry to return, is linearizable and the program
  cannot observe the crate's internal state between its visible operations. For the allocator
  and `Arc`'s counts that is their specification; a bug that breaks it is outside what the run
  can find, so a `PASS` with `--opaque` says nothing about those crates. Code the crate calls
  back is the program's, and is never folded: the decision looks at the innermost function
  outside `core`, whose generic code, such as an atomic's methods or `drop_in_place`, runs on
  behalf of whichever crate called it.
- **`--preemptions`.** The bound is complete for the runs within it only if a state is expanded
  again whenever it is reached with fewer preemptions, which the explorer does, and if the last
  thread to step is part of the state, which the hash includes under the bound. A run with more
  preemptions is never claimed: the verdict is `INCOMPLETE` whenever one was cut.
- **Liveness over coarse steps.** `--leads-to P,Q` judges `P` and `Q` only at step boundaries and
  finds lassos in the graph of coarse steps. That is sound and complete for weakly fair runs of
  single statements if (a) the step reduction above holds for infinite runs too, which needs every
  step to be finite: a thread that loops forever without a visible operation exhausts the step
  budget and fails, so no fair run hides inside one step; and (b) a thread is enabled in a state
  exactly when the explorer took a step of it there, so weak fairness on coarse steps is weak
  fairness on statements. Both are to be proved.
- **A lock taken and released in one step.** Weak fairness does not carry over to a coarse step
  that holds both: a process can take and release a lock forever in one step each time, starving
  another that is disabled while it holds the lock, in a run that is fair on statements and unfair
  on steps (`proofs/src/Lassos.antt`, `weak_fairness_does_not_carry_over`). Both checkers split
  such a step when a liveness property is checked. In `check.rs` an unlock in the step that took
  its lock becomes its own transition, as under `--fine`, and so does each unlock and send of an
  `unfair` process, which may stop before it. The explorer already ends a step where a
  `std::danger` call starts, so a Danger lock and its unlock never share one; under `--opaque`, once a
  call into an opaque path has done something visible, the step ends where the next such call
  starts, which splits a lock and its release as `check.rs` does. `heap`, `global`, `alloc` and
  `std::sync::arc` are exempt: their calls never return holding what another thread waits for,
  so folding two of them hides no state where a thread is disabled, which is the obligation for
  that list. Splitting them too cost `leads_to` 16 times its states. `Completion.antt` proves
  the split at the acquire: a loop that ever holds the lock shows it held in its coarse image,
  given the holder's unlock is always enabled and so fires in a fair loop. `check.rs` ends the
  step after the body instead, with the unlock pending; that rests on the same two facts, since
  the body's operations are local to the lock holder and the pending unlock is the holder's only
  next move, but the proof is about the split at the acquire. `lock_lasso.dg` in `dangerc`'s fixtures and the
  explorer's `explore/lock_lasso.rs` are the counterexample.
- **Eventual visibility.** As `check.rs` assumes under weak orderings, every write becomes visible
  to every thread eventually: a step whose atomic access took a write older than the latest is
  never part of a fair cycle. A cycle repeats its states, so such a step would read the same stale
  write forever. This can hide a lasso only where the program rewrites the same value again and
  again, so that a stale read and a fresh one are indistinguishable; that is to be proved harmless.
- **Fairness by thread number.** Without `--fair` every thread is fair. With it, a thread is fair
  when the proc it was seen running is one `--fair` names, or when it was never seen running a
  proc, as `main` and the runtime's threads are not. Threads are numbered in spawn order, so if two runs give one number to threads of
  different procs, the number is fair when either is. Danger's `main` spawns each proc's threads
  in a fixed order, which rules that out; another program may need it checked.
- **Liveness within bounds.** Under `--preemptions` the graph has only steps within the bound. A
  thread whose step was cut still counts as enabled, so a cycle that leaves it out is not taken
  for fair: a reported lasso is a real fair run. No lasso found is a `PASS` only without the bound,
  and a search that `--max-states` stops checks no property.
- **The prefix before the first spawn.** No history is recorded before a second thread exists, so
  the history component of its key is empty.

## Results

Measured on a 24-core x86-64 Linux host, one run at a time, each under a 6 GB address limit, with the fork's `-O3`
build. The programs are in the fork's `compiler/interpreter/explore/`. Every run with
`--preemptions` also has `--opaque heap,global,alloc,std::sync::arc`. States are counted with dangling
pointers merged (see the proof obligations), which left every verdict as it was and cut states
by up to 18%; times are from before that change.

| Program | Options | Verdict | States | Time |
|---|---|---|---|---|
| racy counter | `--preemptions 1` | FAIL (lost update) | 736 | 0.19 s |
| Peterson | `--preemptions 2 --invariant at_most_one_inside` | INCOMPLETE, holds within the bound | 4,791 | 0.92 s |
| Peterson `bug` | the same | FAIL (invariant) | 652 | 0.17 s |
| Peterson `weak` | the same | FAIL (invariant) | 502, before the merge | |
| shrunk MPMC | `--preemptions 2` | INCOMPLETE, holds within the bound | 5,130 | 1.2 s |
| shrunk MPMC `publish_first` | `--preemptions 2` | FAIL (assertion) | 1,469 | 0.66 s |
| `opaque_drop`: a lost update in a `Drop` run from `Arc::drop` | `--preemptions 2` | FAIL (assertion) | 5,042 | 1.9 s |
| `blocked --feature bug`: `main` returns while a thread waits | `--preemptions 2` | FAIL (BLOCKED FOREVER) | 55 | |
| `blocked` | `--preemptions 2` | INCOMPLETE, holds within the bound | 3,474 | 0.35 s |
| `leads_to`: a spin wait for a flag another proc sets | `--leads-to always,done` | PASS | 1,465 | 9.7 s (dev build) |
| `leads_to --feature bug`: the flag is never set | the same | FAIL (a fair lasso) | 210 | 2.1 s (dev build) |
| `leads_to` | `--leads-to always,done --fair waiter` | FAIL (the setter may never run) | 1,465 | 11 s (dev build) |
| `leads_to` | `--leads-to always,done --fair waiter,setter` | PASS | 1,465 | 12 s (dev build) |

Every counterexample's replay is checked: none printed `REPLAY NOT FAITHFUL`. `--replay` with
buggy Peterson's vector reports its invariant, and an out-of-range vector `REPLAY DIVERGED`.

**Emitted Danger examples.** Of the bugs native code can show (see Gaps), with
`--opaque heap,global,alloc,std::sync::arc --model-heap --waiting 1024` on the `-O3` build:

| Example | Preemptions | Verdict | States | Time |
|---|---|---|---|---|
| `termination unsigned_counter` | 2 | FAIL (debug-build overflow) | 464 | 11 s (without `--model-heap`) |
| `epoch_reclamation load_before_pin` | 2 | FAIL (`assert!(value != POISON)`) | 70,213 | 73 s |
| `epoch_reclamation skip_stale` | 2 | FAIL (the same) | 71,149 | 76 s |
| `epoch_reclamation lag_one` | 2 | not found in 600 s | | |
| `epoch_reclamation lag_one` | 3 | FAIL (the same) | 307,945 | 250 s |

Every counterexample replays faithfully. `lag_one` needs three preemptions: `POISON` stays in a
freed slot only until the writer's next step reuses it, and the reader must pin after the
writer's first advance (a switch away from the writer), load `head` before the writer swaps it
(a switch back), and read in that one step (a third). The writer never blocks and the other
reader cannot help, so no run with two preemptions reaches it.

**Where an emitted state's cost went.** `--count-statements` attributes every statement to the
function it ran in, and takes a census of the snapshots. Without `--model-heap`, 60% of emitted
epoch's 4,700 statements a state were the heap cycling pages (`page::extend`, `free_empty_pages`,
`segment::map`), and its procs ran 2%. A waiting snapshot cost about 3 MB, almost all the race
detector's history: `page::extend` writes across each new page, making a line of history per 256
bytes, and a snapshot copies its history whole. `--model-heap` takes the heap's four entry points
over, as Miri does: each object is a block of its own, so none of the heap's code runs. That cut
emitted epoch to 413 statements a state, raised it from about 140 to 950 states a second, and
lowered its peak from 4.5 GB to 366 MB; 506 waiting snapshots then hold 5 MB of chunks and 19,000
lines of history in all.
Paxos was not tried: the prototype needs 4.7 million model states, and each native state costs
the runtime's states too.

**Speed.** Per state the `-O3` build expands about 4,700 states a second on Peterson's first
20,000, 5,300 within two preemptions, and 2,600 on the racy counter's first 300. The prototype
explores `mpmc_queue` (`crossbeam_fix`) at about 217,000 states a second, so on these small
programs the explorer is about 40 to 80 times slower per state, and an emitted Danger example,
whose states each run thousands of the runtime's statements, slower again. Against the version
the review left, the runs above are 12 to 85 times faster in all: Peterson within two preemptions
went from 31 s and 29,511 states to 0.92 s and 4,921, `blocked` from 30 s to 0.35 s. Three changes
made that:
- **Mappings where the heap expects them.** A fresh mapping goes just below the lowest live one.
  Random fresh addresses had broken the heap's assumption that a new mapping ends where the last
  began, so it mapped twice for every aligned segment and each step ran 2.5 times the statements;
  with them in place the heap's states merge too, which cut the bounded Peterson search's states
  sixfold.
- **Shared parts.** A snapshot shares a world's blocks in 64 parts, and its statics and their
  addresses. The current explorer also groups read-only statics in a separate shared part.
- **Waiting snapshots.** Breadth first, a state's ancestors have left the 64-snapshot cache by the
  time it is expanded: rebuilding them ran 84% of all statements. A waiting state now keeps its
  snapshot, and rebuilding runs none.

A profile of the bounded Peterson search after these finds dropping values 19%, the allocator
about 15%, interpretation about 40%, snapshots about 10% and hashing about 6%.

**Memory.** These older figures predate canonical key storage. Peterson's first 20,000 states peak at 787 MB with 8,192 snapshots waiting, the bounded
search at 18 MB. A snapshot costs what its steps wrote since the state before: a few kilobytes for
Peterson, 700 KB for emitted `epoch_reclamation`.

**Against `danger check`.** The verdicts agree where the native program keeps what the model
checks, but the state counts cannot: the explorer counts the runtime's states (allocator, `Arc`,
threads, `Mutex` and `Condvar` futexes) and the prototype the model's. `peterson` has 74 states in
`danger check` and its native program 4,921 within two preemptions.

## Where the model lowering plugs in

The explorer takes its predicates as functions in the program: `--invariant`, `--leads-to`,
`--eventually-always` and `--refines` name them by path, and the same lists in `Exploration` are
what the model lowering's `std::danger` hooks will fill. For a refinement the lowering gives three
functions: the mapping from the generated view of the state to the spec's state as plain data,
the spec's `init` on a reference to it, and its `next` on two. Until then, a hand-written stand-in
does the same; `explore/refines.rs` is one.

**Danger programs.** A program lowered from Danger, marked by the `__dg_total` its lowering
defines, gets `--model-heap` unless `--no-model-heap` says otherwise.

**Reduced steps.** In a lowered Danger program a step takes the shape `(R|N) L*` of
`Reduction.antt`, unless `--no-reduction` says otherwise: one operation, then left movers up to
the start of the next operation. A `std::danger` call is sorted by its name
(`Reduction::kind` in `machine.rt`):

- an operation: the model build's `operation`, `send`, `receive`, `lock`, a gate's `wait`, `open`
  and `is_open`, `spin_wait`, `finish`, `leave`, and the model reads `is_at` and `is_done`;
- `at_label` joins the step before it. A step ends at a label, since `leave` follows at once;
- an unlock, `Locked`'s `drop`, is a left mover, and the step takes no operation after it;
  under a liveness property it is an operation, as `check.rs` splits it (`Lassos.antt`);
- anything else, such as `Pid::new`, `choose` or a held lock's `deref`, is the process's own
  work and joins the step.

Outside `std::danger`, an operation starts where a thread enters `core::sync::atomic`, `std` or
`os` code outside the `--opaque` paths. A second visible operation in one step with no such entry
before it is counted, and the bounds name it as `UNSOUND`. None of this has been built yet: it
is on the fork's `wip/explorer`, for the integration build to compile and measure.

A send stays an operation: `Mailboxes` keeps one FIFO queue per receiver, and sends from two
senders to one queue do not commute (design review §1.1). `World.antt` proves sends left movers
for per-sender channels, which the fork's runtime does not have.

`Merging.antt` discharges the obligation. Its state is `World.antt`'s channels and locks, a
memory, and each process's own locals; a step is a World operation with a change to its process's
locals, an operation on memory and locals, or local work. `local_work_moves_left` and
`an_unlock_with_local_work_moves_left` give the left movers, and
`merged_steps_reach_every_state` instantiates `Reduction.antt`'s `reduction`: every run of single
steps reaches its final state by a run of merged steps. Plain accesses inside a step stay under
the step reduction's obligation above.

**Daemons.** `--daemon PROC,..` names procs that run forever by design, as a Danger `daemon`
does. A model build's `main` joins them, so a state where no thread can move and every live
thread but `main` runs a daemon proc is the run's end, judged like a run that returned: final
invariants, refinement and liveness, as `check.rs` leaves daemons out of its deadlock check. A
native build leaves them unjoined, and a run that ends while a daemon waits is not `BLOCKED
FOREVER`.

## Gaps

- Two endless threads cost tens of thousands of states, and two endless writers to one atomic
  more than the explorer reaches. With `SeqCst`, `--model-heap` and `main` joining both, a store
  loop beside a load loop closes at 57,031 states, and stores to two different atomics at 84,956,
  but stores or swaps to one atomic run past 100,000, and `lock_lasso.rs`, two test-and-set loops
  on one lock, past 1,000,000. A likely cause is that each atomic keeps its 16 newest writes, each
  with its own view, even those no thread can read any more: a `SeqCst` access never reads below
  the global view. Dropping a write older than every thread's oldest readable one would merge
  them; its obligation is that such a write is never read nor placed after again. The explorer
  now drops them after every step (`History::prune`, fork `wip/explorer`, not yet built or
  measured), on the argument that views only grow. Under
  `--preemptions 2` or `3` the search ends, but the starving cycle costs a preemption each round,
  so it is not in the bounded graph. Until then, `lock_lasso.rs` cannot show its `FAIL`.
- Refinement, strong fairness and the `--spec` explorer are not ported. Strong fairness is per
  receive from a sender, which needs the mailbox events that the model lowering's hooks will give.
- `danger emit`'s native Rust drops labels, `invariant`s and aux code, so only a bug that a
  native `assert!` or a debug-build overflow catches can show: `epoch_reclamation`'s three
  variants (`assert!(value != POISON)`) and `termination`'s `unsigned_counter`. `mpmc_queue`'s
  failures are aux checks ("an enqueue that finished before it began is still queued"),
  `alternating_bit`'s are invariants on what was delivered, and `peterson`'s `mutual_exclusion`,
  `termination`'s `no_false_alarm` and `paxos`'s `agreement` are invariants: none has anything
  native to fail.
- The interpreter's `theorem_test` does not cover the explorer.
- Without `--model-heap`, the heap's pages make each emitted state cost 4,700 statements and each
  waiting snapshot 3 MB.
- Spurious futex wakes and weak compare-exchange failures are not explored, and a use of a freed
  heap object is not a fault; every verdict says so.

## Passes the MIR explorer cannot give

A failure that the MIR explorer reports is a real run. A pass is only as good as the runs behind it, so
`danger` changes a `PASS` to `REFUSED`, with exit 3, unless both of these hold:

- **The toolchain passed a comparison.** `crates/dangerc/tests/mir_agrees.rs` runs random programs through
  the explorer and through a plain search of every run. An explorer that agreed on all of them names the
  version of its rules in its report. No released toolchain does, so none of their passes stand.
- **The comparison covers the model.** Its programs are made of integers, `bool`s and arrays of them, `aux`
  code that reads and asserts about them, `choose(0..n)`, small functions and constants, `param`s with an
  unnamed `model` block, monitors over messages, `lemma`s, labels and invariants. Beside those, a
  program has one of these:
  - `Mutex` locks with `until`, every kind of mailbox, locals changed through a `&mut`, and every operation on
    a shared word. Claims may be about what was `sent`, `received` or is `waiting`, and about liveness;
  - operations without a lock, with a liveness property under each kind of fairness, or a `refines` of a
    one-number `spec`;
  - the same operations with any mixture of `relaxed`, `acquire`, `release` and `acqrel`, and an invariant.
    A word may have `seqcst` operations only, if every operation on the other words that reads acquires and
    every one that writes releases;
  - `#![panic(unwind)]`, with `catch_unwind` around locks and panics, `load`, `store` and an invariant.

  Structs, closures, loops over an iterator in a claim, any other mixture, or an explorer option other than `--fine`
  and `--max-states` is refused by name. `crates/dangerc/src/covered.rs` has the list.

The `next:` line names the way to a verdict. That is `--explorer local` for a model that calls nothing
outside its file. Otherwise, move what the claims are about into such a model.

In a Cargo package, `danger` checks such a model locally even if a toolchain is configured, and says so.
Only a model that names its crate or a dependency, or that the local checker cannot run, goes to the MIR
explorer. The local checker is the weaker one in one way: it runs the Rust code that a model calls as
native code, so it does not see undefined behavior or a heap leak in it. Ask for that with `--explorer mir`.

The rule is for models. An ordinary Rust or Rattle program has no claims or `aux` code, and its pass stands
if its sources use neither a relaxed ordering nor `std::danger::choose`.

If a check fails with `--fine` alone, confirm the failure with `--explorer local`: released toolchains can
separate `aux` code from the operation that it belongs to.

## Relaxed accesses

The MIR explorer runs each atomic operation of a program as weak as it was written, though the MIR that a
build compiles has every read acquire and every write release. It takes the ordering from the call of
`core::sync::atomic`, and leaves the standard library's own operations as strong as the library's proofs
have them.

- **A relaxed read** keeps its process from reading an older value of that word, and passes on nothing else.
  Whoever learns of the read, as through a later release, cannot read an older value either.
- **A weak wait.** A `load .. until` that finds the newest write, and not what it waits for, has seen that write
  and finds no older one from then on. The explorer keeps this step, so a wait for a value that is
  gone breaks `deadlock`.
- **A relaxed write** passes on only what its process had seen at its last release fence. A
  read-modify-write also passes on what the write that it took did, so a chain of them hands over what
  the first released. A plain relaxed store, even by the same process, does not.
- **An acquire fence** acquires what the relaxed reads before it found.
- **A failed `cas`** has its own ordering, as in `cas@acqrel/relaxed`.
- **No load buffering:** no process reads what depends on its own later write. C++ without load buffering
  (RC11), with C++20's release sequences, gives the same answers.
- **A `seqcst` operation** passes over no write that an earlier one has made or could have seen. It acquires
  only what the write that it reads passes on.

`the_mir_explorer_gives_the_known_answers_about_weak_memory` in `crates/dangerc/tests/mir_agrees.rs` checks
the usual litmus tests, and `the_mir_explorer_finds_just_the_outcomes_that_the_axioms_allow` holds every
outcome of random ones against the axioms of RC11. A pass stands as
[above](#passes-the-mir-explorer-cannot-give), which leaves out `seqcst` operations beside weaker ones: there
C++ may order the `seqcst` operations in a way in which they did not run, so the explorer can miss a failure.
No random program is in Rust, so a `PASS` over a Rust or Rattle program that uses a relaxed ordering is
refused, and so is one over a model that may call such code of its package.

The local checker runs sequentially consistent steps only. It gives a program with weak orderings a verdict
if it is robust, and otherwise names the race and `--explorer mir`.

## Explorer speedups and readable counterexamples

Recent explorer work in the Rattle fork (`compiler/interpreter/src/{explore,machine}.rt`,
`machine/{atomics,world}.rt`) adds four improvements without changing semantics:

1. **Stateless spin-waits as `Kind::Local`:** `std::danger::spin_wait` folds into its `load ... until`
   step instead of splitting a second state PC per spin iteration. On `gzippy/src/infra/reorder_window.dg`
   (unbounded weak-memory `@acquire`/`@release`, TLA+ `refines`, and P-monitor liveness), this cuts the
   explored state space from **48,059 states / 49.13 s** to **26,434 states / 22.87 s** (**1.82× fewer
   states, 2.15× faster**), and cuts `examples/mixed_cargo` from **579 → 507 states**.
2. **Refinement transition memoization (`refines_cache`):** `Explorer::refines` caches accepted
   `(refinement_idx, from_bytes, to_bytes)` pairs so repeated transitions between the same abstract
   images skip re-interpreting the TLA+ `next` predicate.
3. **Sleep-set partial-order reduction (Godefroid):** When exploring safety/invariants without
   liveness, refinements, `--fine`, or `--preemptions`, each step records its read/write memory
   footprint (atomics, non-atomic shared accesses, and a virtual fence address for weak-memory
   `SeqCst` operations so Dekker/Peterson fence ordering is preserved). Independent transitions
   already explored from a state are carried into children's sleep sets (with sleep-set intersection
   revisiting on state revisit), pruning redundant interleavings while preserving every reachable
   state and asymmetric invariant violation (`por_bench.dg` `--sequential`: 308 transitions pruned,
   3,874 → 3,515 states; `por_bench.dg` weak-memory: 166 transitions pruned).
4. **User-frame counterexamples:** `Machine::place_of` walks past `std::danger::`,
   `std::danger_aux::`, `core::`, `std::`, and `os::` wrapper frames to report the user function,
   MIR path, and Danger operation name (e.g. `mixed_cargo::work_queue::complete at [4, 1, 2, 3] (operation)`
   instead of `std::danger::model::operation at [0]`).

## Driving the explorer from `danger`

For [backend setup](backends.md), use a local Linux toolchain or set `DANGER_BUILD_HOST`
to a remote Bash command. `danger doctor --probe` reports whether the compiler supports
MIR exploration and Danger model lowering. Upstream Rattle can explore compatible Rust
and Rattle binaries. Compiling `.dg` models to MIR needs the fork.

```sh
danger check path/to/main.rs --explorer mir --max-states 50000 --json
danger check --explorer mir --bin worker
danger test examples/mixed_cargo --list
danger check examples/mixed_cargo --module work_queue --spec WorkAccounting
```

The local and MIR explorers have no default state count limit. Use
`--max-states N` to stop before admitting a distinct state beyond N. A
revisit at the limit can still close a cycle. The initial state costs one
slot. State IDs, parent links and strongly connected component indices
use the machine's index width. The script's thread and choice numbers
are separate. [StateBudget.antt](../proofs/src/StateBudget.antt) proves
`exact_budget` and `no_implicit_cutoff` for finite admission sequences.
They assume correct recognition of revisits and sufficient resources.
This does not prove that the state space is finite. Older MIR binaries
can impose their own defaults.

Treat incomplete or refused runs as missing verdicts. `danger check` gives each its own
[exit code](cli.md#claims) on both paths.

A model that draws many states keeps both explorers there for minutes
without a word on stdout (`peterson.dg` with the MIR explorer was past
130,000 states after 5 minutes), because the explorer prints its report
only once the run has ended. `danger check` names the wait on its own:
every 10 s it prints `mir explorer still running (Ns)` on stderr until
the run ends, with the state cap the run is under (`-- --max-states N`
or none). To end in a verdict instead of waiting the model out, bound
the search after `--`: `-- --max-states N` reaches the bound and answers
`RESULT: INCOMPLETE, N states`. `--quiet-mir` stills the beats.

```sh
# Explore a .dg file with the MIR explorer instead of the prototype interpreter
danger check examples/peterson.dg --explorer mir -- --preemptions 2 --sequential
danger test  examples/peterson.dg --explorer mir -- --preemptions 2 --sequential

# Explore a native Rattle .rt file or Rattle crate directory (with src/main.rt)
danger check path/to/program.rt
danger check path/to/rattle_crate/ -- --preemptions 2 --max-states 20000
```

- For `.dg` files, `danger check --explorer mir` / `danger test --explorer mir` compiles the model
  build with `rattle mir --danger-model` (forwarding `--variant`, `--model`, `--spec`, and `--fine`),
  reads the emitted `danger: explore ...` metadata flags (`--opaque`, `--invariant`, `--leads-to`,
  `--eventually-always`, `--refines`, `--daemon`, `--fair`, `--strong`), and invokes
  `rattle interpret --explore` with any extra flags passed after `--`.
- For `.rt` files and Rattle crate directories, `danger check` compiles the Rattle crate to MIR and
  runs `rattle interpret --explore`, reporting the explorer's `PASS` / `FAIL` / `INCOMPLETE` verdict
  directly.
