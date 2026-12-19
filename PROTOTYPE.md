# The Danger prototype

`dangerc` (the `danger` command) implements the modeling half of [DESIGN.md](DESIGN.md). The
language it accepts is described in [docs/syntax.md](docs/syntax.md). This page covers what is
particular to the prototype: the commands, how each construct is lowered, the limits, and what the
checker reports.

```
./danger test  examples/paxos.dg [--quick] [-- CHECKER OPTIONS]    # every `expect` in the file
./danger check examples/paxos.dg [--feature NAME]... [--model NAME] [--spec NAME] [--fine]
               [-- --max-states N --no-liveness]
./danger run   examples/paxos.dg [--feature NAME]...
./danger emit  examples/paxos.dg            # writes the generated Rust and prints the directory
scripts/verify.sh [--quick]                 # `danger test` on every example
```

A `.dg` file is Rust plus Danger's items and statements. `rustc` type-checks and borrow-checks the
two Rust programs it becomes:

* **native:** each process is a function on an OS thread, and ghost code is erased.
* **model:** each process is a resumable state machine that the explorer in `danger-rt` steps.

Any Rust item passes through to both builds. A `struct` or `enum` without a `derive` gets `Clone,
Debug, PartialEq, Eq, Hash, PartialOrd, Ord`, plus `Default`, because model state must be
hashable. The type of `ghost` state must be `Clone + Eq + Hash + Debug + Default`. An enum named
`Msg` is the message type.

## Lowering

| Construct | Native | Model |
|---|---|---|
| `load`, `store`, `cas`, `fetch_*`, `swap` | `std` atomics, SeqCst | one step each (N) |
| `load S until C` | spin, then `yield_now` | disabled until `C` holds, then one step |
| `lock M [until C] { .. }` | `Mutex` plus a `Condvar` per lock, which every unlock notifies | acquire is a step (R), disabled while held or while `C` is false; the unlock joins the step that holds it (L) |
| `receive { .. }` | a mutex-guarded queue per process, scanned for the oldest wanted message; the timeout is 20 ms by default | disabled until a message is eligible; one step per (sender, message) choice, plus the `else` arm. A receive whose arm bodies interleave is lowered arm by arm. |
| `send` | push, and notify | appended to the step (L); `lossy` and `duplicating` receivers branch over 0, 1 or 2 copies |
| `machine` | the same as the `proc` it desugars to | the same |
| `choose` | a pseudo-random value | every value |
| `announce` | erased | runs each observing monitor's handler in the step |
| `spec` | absent | a separate model with one process per action, explored by `--spec NAME` |

A step starts at an interleaving point and runs local code, ghost code, sends and unlocks until
the next one: `(R | N) L*`. `danger check --fine` instead gives every send and unlock its own
transition. `danger test` requires the two modes to agree on every expectation, which is the
prototype's empirical check of the reduction it relies on.

## Rules the compiler enforces

* **Shared state:**
  * A shared atomic may be touched only by the operations above.
  * A `Mutex` may be touched only inside `lock`.
* **Ghost state:**
  * Ghost state may not flow into real code.
  * Ghost code may not assign real variables.
  * A `transition` reads only shared and ghost state.
* **Locals across interleaving points:**
  * A `let` whose scope contains an interleaving point needs a type.
  * Such a local must hold a value at every interleaving point: use `.take()` rather than moving
    out of it. This is the rule for a variable held across an `.await`, and `rustc` enforces it
    on the generated state machine.
* **Control flow:**
  * `break`, `continue` and `return` may not leave a `lock` block.
  * `receive` may not appear inside a `lock`.
  * `goto` must end its block.
* **Messages:** `from` is not allowed on an `unordered` mailbox.
* **Specs:** a `refines` block maps every spec variable, and only those.
* **Expectations:** every feature an `expect` names must be read by some `cfg!(feature = ..)`.
* **Names:** names beginning with `__` are reserved for the compiler.
* **Prototype limits:**
  * `match` and `if let` may not contain an interleaving point.
  * At most 64 processes.
  * SeqCst atomics only.

## What the checker reports

The checker runs an exhaustive BFS over the reachable states. It stores fingerprints only and
rebuilds counterexamples by replaying from the initial state, so every counterexample is a
shortest one. A run reports one of:

* **Safety violations:**
  * `INVARIANT VIOLATED`;
  * `TRANSITION VIOLATED`;
  * `REFINEMENT VIOLATED`;
  * `ASSERTION FAILED`. This includes any panic in the step (overflow, indexing, `unwrap`), an
    unhandled message, and a failed monitor assertion.
* **`DEADLOCK`:** no process can move, and either some non-daemon process is unfinished or some
  process waits on a lock.
* **`LIVENESS VIOLATED`:** shown either as a lasso (a prefix, then a cycle that repeats forever),
  or as a state where the system may stop because no process with fairness can move.

The fairness assumptions are printed with every run: weak per process (unless `unfair`), strong
for `strong` processes, strong for receiving from each sender, and per action in a spec.

Every trace step names the process, the source statement it moved from and to, and every
variable that changed.
