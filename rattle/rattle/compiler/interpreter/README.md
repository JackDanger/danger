# An interpreter for MIR

> **Notice:** Modified from upstream `anthropics/rattle` by Jack Danger for Danger (2026). See [CHANGES.md](../../../CHANGES.md).

This crate runs a MIR program once, with a seed deciding every choice that [the semantics](../../logic/semantics) leaves open. We use it to test lowering without a backend, as a reference for backends, and to find undefined behavior in programs that aren't proved yet.

```rattle
let mut program = Program::new(CompilationConfig::default());
program.add_function(id, "factorial", function);
println!("{}", program.run(id, &[21], &Options::new()));
```

```text
faulted: Overflow
  thread 0, in factorial at [4]: an assignment
```

`rattle interpret` does the same for a crate's `main`, and takes a `--seed`.

A position such as `[2, 4]` means the fourth statement inside the function's second, in whichever branch was taken.

The crate is proved safe, and `specs/Holding.antt` says what it keeps true of the handles and values that it holds. It isn't proved to agree with the semantics. The compiler trusts it to compute constants, and a program's proof is about the MIR that holds their values. `tests/` has most of the semantics' examples, ported by hand.

## Reading it beside the semantics

The folders of `src/` are named after the semantics' libraries, with memory under `machine/`, and each file names the one that it follows. Start at `machine.rt`, `denotation/frame.rt` and `denotation/expressions.rt`. Types and layouts come from `compiler/backend/abi/layout`.

There are no trees here. Where the semantics gives a node, the interpreter performs the operation or makes the choice at once.

## What it doesn't explore

Each run is meant to be one that the machine allows, cut off by `Options::limits`. But many that the machine allows are unlikely, and these never happen:

- A run on a target other than x86-64.
- A run with any argument or environment variable.
- A short or interrupted read or write, an interrupted sleep, or a refused map, remap or spawn, unless `Options::is_unreliable` is set.
- Any other failure of a read or a write on a standard stream.
- Running out of stack before `max_interpreted_call_depth`, or of room for tables while a function's terms need fewer than `max_held_types` parts of witnesses.
- A block of more than `max_interpreted_block_bytes`. Mapping one is refused, storage for one overflows the stack, and such a static ends the run as `NoRoomForStatic`.
- A store of over `max_interpreted_elements` bytes in which `[x; N]` and the like stand for more values than that, or a value that holds that many others at any depth, not counting equal elements at the end of an array. The run ends as `NoRoomForArray`, as it does if a value's bytes are needed and wouldn't fit in a block.
- Different bits for the NaNs in one `[x; N]`.
- A block in the gap that a partial unmap leaves, or a remapped block that overlaps its old pages.
- An atomic access that reaches back past the latest `MAX_ATOMIC_MESSAGES` writes.
- A `Fetch` that has to retry. Where the semantics makes it a loop, the first try succeeds.
- A switch of threads within a statement, such as between a bulk copy's load and its store, or between a spawn and the checks that start its function.
- A step after `main` has returned, such as freeing its thread locals.
- A sleeper that wakes for no reason once every thread is blocked. The run ends as `Deadlocked` instead.

A new block goes at a random address, or at the one that was freed last. So blocks are seldom adjacent, and earlier addresses aren't reused. Pointers to functions and tables are random too, so in practice no two are made equal.

## Where it differs

- There is no foreign code, and the only system calls are `read`, `write`, `report`, `exit_group`, `clock_gettime` and `nanosleep`. Another call in `Options::system_calls` ends the run as `LacksSystemCall`, whatever its arguments, and any other faults.
- Time is simulated. A step takes 100 ns, and the clock skips to the first deadline when every thread is asleep.
- Laying out a type that was never added ends the run as `Undeclared`. The semantics aborts, as it does for any type with no layout.
- Laying out a type that holds more than `max_held_types` others ends the run as `TooComplex`, and so does finding one through that many parts of witnesses, except as generic code starts. The semantics has no such limit.
- A place past the end of the address space faults at once. The semantics would allow an access of no bytes there.
- If a statement has both a fault and a type overflow, either may be reported.

## Computing a constant

`Program::compute` differs in five more ways:

- A static is initialized when it is first read. See `machine/lazy_statics.rt`.
- Every static is read-only.
- Reading any byte of a writable static whose first value holds a cell ends the run as `ReadCell`, unless its options allow that.
- A value of no size keeps its fields, so they count toward `max_interpreted_elements`.
- Reading a pointer as a number faults, since the address will differ at run time. `Addr` still works, as the library moves pointers with it.

## Exploring every run

`rattle interpret --explore` runs `main` in every way that the choices above allow, breadth first, and reports the first run that fails: an assertion or other panic, a fault such as a data race or a use of a freed stack block or mapping, a deadlock, a thread still waiting when the run ends, an exit with a status other than 0, or a state where an invariant is false. `src/explore.rt` does it, and `explore/` has small programs to try it on.

```text
rattle interpret --crate-name peterson --feature peterson/bug --explore ... peterson.rtm
```

- **A step** runs one thread until it does something another thread can see: an atomic access, a fence, a futex wait or wake, or a spawn. It also ends when the thread blocks or ends. A call into `std::danger`, Danger's mailboxes, locks and gates, is one such operation: the step ends where it starts, and the next runs the whole call unless it blocks. Plain accesses fall inside steps, which is sound only for a program without data races, and the explorer reports any race it meets. With `--fine` a step also ends at each plain access after the first spawn, so the two modes should agree on every verdict.
- **The choices** are which thread steps, which write each atomic read finds, which waiter a wake takes, and whether a sleeper's timeout fires. `Choices` replays a script of them and records how many there were of each, so that the explorer can enumerate the rest. Addresses stay with the seed. With `--sequential`, an atomic read finds only the latest write.
- **State equality** compares canonical word sequences. A block's name records its static identity or the allocating thread and its lowest free slot. Pointers into live blocks use a block name and offset. Memory is a sorted list of complete block keys. The explorer also records symbolic pointer aliasing, remaining input and relative deadlines. Equivalence assumes programs cannot distinguish omitted details such as unexposed raw addresses or the absolute clock.
- **Storage** retains exact component and state keys, parents and step choices. By default the search has no state-count cutoff. `--max-states N` stops with `INCOMPLETE` before the next new state beyond N. `--count-statements` reports key sizes. While a state waits for expansion the explorer keeps its snapshot, up to `--waiting` such snapshots (32,768 with `--model-heap` and 8,192 otherwise). Past that, the explorer restores the nearest ancestor that a cache of 64 snapshots holds and replays the steps since. Snapshots share thread data, the type table, unwritten blocks and 512-byte chunks of memory. `--by-replay` replays each state from the start on a fresh machine to check the cache. The [key format and assumptions](../../../../docs/explorer.md#mir-component-storage) explain which details are compared.
- **A report** gives each step's thread and where it went, and the script that reaches the failure. `--replay a,b,c` reruns that script, or use `--replay @FILE` for comma-separated choices on the interpreter host. A successful script reports `REPLAYED` and checks the invariants along one schedule. Replayed failures still report `FAIL`. Invalid choices and unused picks on a clean exit give `INCOMPLETE`. Use `--by-replay` to explore other schedules too.
- **The runtime's own atomics** are interleaving points too, in the allocator, in `Arc`'s counts and in spawning and joining, and they multiply a native program's states. `--opaque heap,global,alloc,std::sync::arc` takes those crates' operations as part of the step around them, which assumes each is atomic to the program. When a liveness property is checked, once a call into an opaque path other than those four has done something visible, the step ends where the next such call starts, so a lock taken and released through opaque calls never shares one step: folding them hides the state where the lock is held, and with it the fair run that starves another thread of the lock (`explore/lock_lasso.rs`). `--preemptions N` explores only runs that switch away from a thread that could have gone on at most N times; a state reached again with fewer is expanded again, and a search that left anything out ends `INCOMPLETE`. `--depth-first` expands the newest state first.

```text
rattle interpret --crate-name peterson --feature peterson/bug --explore --opaque heap,global,alloc,std::sync::arc --preemptions 2 --invariant at_most_one_inside ...
INVARIANT VIOLATED: `at_most_one_inside`
RESULT: FAIL, 652 states, 1354 transitions, 347751 statements, in 0.23s (2777 states/s)
```

Until Danger's predicates compile to functions over a view of the state, an invariant is either an assertion in the program, or a function named by `--invariant` that returns a `bool` and takes nothing or a reference to the static named by `--state`. It runs on a thread of its own after each step, sees the latest write of each atomic, and records nothing.

`--leads-to P,Q` checks a liveness property: whenever `P` returns true, `Q` does then or later, on every run that is weakly fair to the fair threads. `P` and `Q` are functions of the kind `--invariant` names. The explorer keeps every step between states and, once the search ends, fails the property where a run can end, or only unfair threads can move, before `Q` holds, or where a weakly fair run can cycle forever through states without `Q`. The report's script then ends in the loop, and says where it starts. As in the prototype, every write becomes visible to every thread eventually, so a loop that only ever reads a stale write is not a fair run. Every thread is fair unless `--fair A,B` names the procs that are; threads that run no proc, such as `main`, stay fair. A thread runs proc `A` while a function named `proc_A` is on its stack, and reports call it `A[k]`, the `k`th such thread spawned. `--eventually-always P` checks that every such run reaches a point after which `P` always returns true: it fails where a run can end, or only unfair threads can move, with `P` false, or where a weakly fair run can loop forever through a state without `P`. A search that `--max-states` stops checks no property. As in the prototype, a fair run is also strongly fair to each action: receiving through Danger's mailboxes from each sender, and any step of a thread whose proc `--strong A,B` names. A set of states that offers such an action and never takes it is not one a fair run stays in; its states that offer the action are dropped and the rest searched again.

`--refines MAP,INIT,NEXT` checks a refinement as the prototype does: `MAP`, called as an `--invariant` is, gives each state's image, which must be plain data with no pointer and is compared by its bytes; `INIT(&image)` must hold in the first state, and every step must leave the image unchanged, a stutter, or make `NEXT(&old, &new)` hold. The first step that does neither is reported with the two images' bytes.

In a program lowered from Danger a step is one operation and the left movers after it, the `(R|N) L*` steps of Danger's `proofs/src/Reduction.antt`, unless `--no-reduction` says otherwise. A call into `std::danger` is an operation, the start of one (`model::leave`), an unlock, which moves left, or the process's own work, by its name; an unlock is an operation when a liveness property is checked. `aux` code behind an unlock starts a step, since another process may take the lock at once and run its own `aux` code first. Outside `std::danger` a step ends where a thread enters an atomic or `std` operation outside the `--opaque` paths, and the bounds report any visible operation that ran past that point. `--daemon A,B` names procs that run forever by design: a run may end while their threads wait, and a state where no thread can move and every live thread but `main` runs one of them is the run's end. After every step, the explorer drops each atomic's writes older than the newest one every live thread has seen, which no access can read again.

`--model-heap` makes each heap object a block of the interpreter's own: the heap crate's `allocate`, `allocate_zeroed`, `deallocate` and `reallocate` don't run, a freed object's memory faults on any use, as a freed stack block's does, and a new object always gets a fresh address under a script. It is the default for a program lowered from Danger, which `--no-model-heap` turns off. On emitted Danger examples it cuts the statements a state runs about elevenfold, since most of them were the heap cycling pages. It cannot find a bug in the heap itself, or one that needs an address reused. `--count-statements` prints which functions ran the most statements in steps, and what the snapshots hold.

## Its own limits

The interpreter's process aborts if it runs out of memory. It uses many times the program's own, so a huge array or vector, a gigabyte of heap or tens of thousands of threads can exhaust it.
