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
- **Not a failure:** a use of a freed heap object. The heap is the program's own allocator over
  mapped pages, so the interpreter sees pages, not objects; a freed object inside a live page
  reads as the allocator left it.
- **Counterexamples:** each step's thread and where it went, and the choice vector that reaches
  the failure. The explorer replays the vector on a fresh machine and says
  `REPLAY NOT FAITHFUL` unless the replay ends in the same failure with no pick out of range.
  `--replay a,b,c` reruns a vector, judging the invariants after every step, and says
  `REPLAY DIVERGED` if a pick is out of range.
- **Invariants, for now:** an assertion in the program, or `--invariant PATH`, a function that
  returns `bool` and takes nothing or a reference to the static that `--state PATH` names. It runs
  on a thread of its own after every step, reads the latest write of each atomic and records no
  access. This lasts until F3's fourth change compiles Danger's predicates to functions over a
  generated view of the state.

## The four changes

1. **Enumerated choices by replay.** `Choices` replays a script of picks and records how many
   options each had; the explorer enumerates a step's picks depth first, as the prototype's
   `Oracle` does. The choices are the thread to step, the write an atomic read finds, the waiter a
   futex wake takes (indexed in thread order, which the hash also uses), whether a sleeper's
   timeout fires, and whether a new mapping reuses the address unmapped last or a fresh one. A
   stack block always gets a fresh address under a script, and a heap object the address its
   allocator gives it, so heap reuse is that allocator's policy and no other's.
2. **Canonical state hashing.** A block is named by what it is when it is a static or a thread's
   copy of one, and otherwise by the lowest free slot of the thread that made it. A pointer hashes
   as its block's name and offset, an access as its rank among its thread's accesses that the
   history still holds. Memory hashes as the sum of its blocks' hashes, each cached while its block
   is unwritten. A pointer into a freed block hashes as the live block and offset its address now
   falls in, or else as its address. Time, deadlines, streams and the generator are left out.
3. **Coarse interleaving with `--fine`.** A step runs one thread to its next visible operation: an
   atomic access, a fence, a futex wait or wake, or a spawn. `--fine` also ends a step at every
   plain access after the first spawn.
4. **Predicates as MIR functions:** the interim form above.

**Bounding the runtime.** A native program's state space includes its runtime: every atomic in the
allocator, in `Arc`'s counts and in thread spawn and join is an interleaving point with a choice of
message age. Three options keep that in reach:
- `--opaque heap,global,alloc,std::sync::arc` takes those crates' operations as part of the step
  around them: an operation is folded when the thread's innermost function outside `core`
  belongs to one of them. A `Drop` or closure that such a crate calls back is then the innermost
  function, so its operations stay visible.
- `--preemptions N` explores only runs that switch away from a thread that could have gone on at
  most N times, as CHESS does. Under it the hash includes the last thread to step. A state reached
  again with fewer preemptions becomes a new node under its new parent, so the nodes already
  under the old one keep the path their picks were made on. A search that left anything out ends
  `INCOMPLETE`, never `PASS`.
- `--depth-first` expands the newest state first.

**States are rebuilt, not stored.** A state keeps its fingerprint, its parent and the picks of the
step from it. To expand one, the explorer restores the nearest ancestor that a cache of 64
snapshots holds and replays the steps from there; the first state, and the first where the
threads' runs part, stay pinned. A snapshot shares every unwritten block with the machine it was
taken from, and all snapshots share one table of types and the program's MIR. `--by-replay`
replays every state from the start on a fresh machine, which checks the cache.

## Against the prototype

| | `check.rs` | the explorer |
|---|---|---|
| Search | breadth first, 64-bit fingerprints | the same |
| Counterexamples | replay of the parent chain's choices | the same |
| Steps | `(R\|N) L*`: sends and unlocks fold into the step before them | `N* V`: plain work folds into the step that ends at a visible operation |
| `--fine` | sends and unlocks get their own transitions | plain accesses get their own transitions |
| Weak memory | release/acquire views per location | the interpreter's: message ages chosen per atomic read, `SeqCst` through a fenced view |
| Races | a robustness check (`Races.antt`) | the interpreter's happens-before race detector, a fault |
| Fairness, liveness, refinement | yes | not yet |

The step forms differ because native MIR has no proven left movers. A futex wake is not one, and a
release store is not one under the interpreter's memory model, so the explorer cannot fold them
forward as the prototype folds sends and unlocks. Its steps instead end at the operations that
another thread can see, which is the reduction of CHESS and of dynamic partial-order reduction's
visible operations.

## Proof obligations

None of these is proved yet. Each is stated so that a proof in `proofs/` can discharge it.

- **The step reduction.** For a program without data races, every state that an interleaving of
  single statements reaches agrees, on everything an invariant or a later visible operation can
  read, with a state reached by an interleaving of `N* V` steps. The argument is
  `Reduction.antt`'s with plain accesses as both movers; what is missing is that a plain access by
  one thread commutes with any step of another when no race is reported, and that the explorer
  reports every race in some explored run. `Races.antt` covers a detector with fewer edges, not
  this one. `--fine` is the cross-check.
- **Partial steps.** Invariants are judged only at step boundaries, as in the prototype.
- **Names are injective.** No two live blocks share a name: slots are taken lowest-free per
  thread and freed with their block, and fixed names hash disjoint tags. With that, equal hashes
  mean the two states are equal up to renaming blocks, except for collisions.
- **Collisions.** Fingerprints are 64 bits and states are never compared, as in the prototype.
  Over n states the chance of any collision is at most n²/2⁶⁵: about 3 in 10⁸ at a million states
  and 3 in 10⁴ at 10⁸. A collision can only drop a state, so it can turn a `FAIL` into a `PASS`.
- **Addresses a compare-exchange sees.** Addresses are not hashed, yet a compare-exchange compares
  them. Two states with one hash must give every comparison the same result. Between live
  pointers that holds, since equal addresses mean the same block and offset, and those are
  hashed. A pointer into a freed block hashes as the live block and offset its address now falls
  in, which fixes its comparison with every live pointer; otherwise it hashes as its raw address,
  which can only split states. Two pointers into different freed blocks that no live block covers
  compare as their raw addresses, which their hashes include. The obligation left is that address
  reuse among mappings is the only reuse a run can observe, given that stack blocks get fresh
  addresses under a script and heap objects get the program allocator's.
- **Names lose some merges.** Two states whose threads hold the same blocks in different slots
  hash apart. That costs states, never verdicts.
- **What the hash leaves out.** The clock, deadlines and the generator: a run's behavior must not
  depend on them. Timeouts are a choice that is always enabled, so a sleeper's deadline value never
  matters. A program that reads the clock may branch on it, so a verdict on one lists the clock
  among its bounds.
- **Output streams.** Two states that differ only in what was printed are merged.
- **Scripted runs differ from seeded ones.** With a script, a futex wait never wakes spuriously,
  and a step runs a thread until its next visible operation instead of for a random length. MIR
  has one compare-exchange, so a weak one never fails spuriously either. A program correct only
  because neither happens is outside what a `PASS` covers, and the verdict says so.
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
- **The prefix before the first spawn.** No history is recorded before a second thread exists, so
  the hash of that prefix depends only on memory, which one thread determines.

## Results

Measured on CT 222, one run at a time, each under a 6 GB address limit, with the fork's `-O3`
build unless marked. The programs are in the fork's `compiler/interpreter/explore/`. Every run
with `--preemptions` also has `--opaque heap,global,alloc,std::sync::arc`.

| Program | Options | Verdict | States | Time |
|---|---|---|---|---|
| racy counter | `--preemptions 1` | FAIL (lost update) | 4,460 | 114 s (dev build) |
| racy counter | no bound, breadth or depth first | not found in 600 s | 30,001+ | |
| Peterson | `--preemptions 2 --invariant at_most_one_inside` | INCOMPLETE, holds within the bound | 29,511 | 31 s |
| Peterson `bug` | the same | FAIL (invariant) | 3,923 | 2.1 s |
| shrunk MPMC `publish_first` | `--preemptions 2` | FAIL (assertion) | 8,643 | 133 s (dev build) |
| `opaque_drop`: a lost update in a `Drop` run from `Arc::drop` | `--preemptions 2` | FAIL (assertion) | 30,172 | 33 s |
| `blocked --feature bug`: `main` returns while a thread waits | `--preemptions 2` | FAIL (BLOCKED FOREVER) | 320 | 5.8 s (dev build) |
| `blocked` | `--preemptions 2` | INCOMPLETE, holds within the bound | 20,834 | 30 s |

Every counterexample's replay is checked: none printed `REPLAY NOT FAITHFUL`. `--replay` with
buggy Peterson's vector reports its invariant, and an out-of-range vector `REPLAY DIVERGED`.

**Emitted Danger examples,** run before `--opaque` looked only at the innermost frame (so these
folded too much and are only a lower bound on the work): with two preemptions, none of
`mpmc_queue`'s, `alternating_bit`'s, `epoch_reclamation`'s or `termination`'s bug variants was
found within 300 s. `mpmc_queue` (the prototype's failing variant) and `crossbeam_fix` held in
47,156 and 67,005 states; `crossbeam_fix,publish_first` held in 83,080 states with two
preemptions and reached the 300,000-state cap with three. The others ran out of time. Paxos was
not tried: the prototype needs 4.7 million model states, and each native state costs the runtime's
states too.

**Speed.** With the fixes, the `-O3` build expands about 1,900 states per second on the racy
counter, 2,800 on Peterson without opaque crates, and 700 to 950 with them; emitted `mpmc_queue`
ran at about 500. The prototype explores `mpmc_queue` (`crossbeam_fix`) at about 217,000 states
per second: per state the explorer is about 80 to 300 times slower on small programs and 440 on
emitted Danger. Before the fixes the same runs reached 4,000 and 4,900, and they now interpret 2.5
times as many statements per state; that change came with rebasing on other work in the fork and
is not yet explained. The wins so far, each on the racy counter's first 300 states: snapshots
instead of replay from the start (5 to 35 states per second, dev build), blocks shared until
written (55), naming blocks and caching each block's and each 512-byte chunk's hash while it is
unwritten (166), and `-O3`. What is left: the hash walks every block a step wrote, including the
runtime's; a step goes through the interpreter's dispatch per statement; and each expansion
restores a snapshot even when the parent is the state just expanded.

**Memory.** A state costs its fingerprint, its parent and its step's picks, plus the cache's 64
snapshots and the hash caches, which keep no bytes alive. Peterson's first 20,000 states peaked
at 263 MB resident, about 13 KB a state with every cache full. A snapshot per state, before
rebuilding by replay, reached 35 GB.

**Against `danger check`.** The verdicts agree where the native program keeps what the model
checks, but the state counts cannot: the explorer counts the runtime's states (allocator, `Arc`,
threads, `Mutex` and `Condvar` futexes) and the prototype the model's. `peterson` has 74 states in
`danger check` and its native program 29,511 within two preemptions.

## Gaps

- Fairness, liveness lassos, refinement and the `--spec` explorer are not ported.
- `danger emit`'s native Rust drops labels and `invariant`s, so `peterson`'s `mutual_exclusion`,
  `termination`'s `no_false_alarm` and `paxos`'s `agreement` have nothing native to check.
- The interpreter's `theorem_test` does not cover the explorer.
- No emitted Danger example's bug was found natively within the time and preemption bounds.
- Spurious futex wakes and weak compare-exchange failures are not explored, and a use of a freed
  heap object is not a fault; every verdict says so.
