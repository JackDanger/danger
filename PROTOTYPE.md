# The Danger prototype: language reference

`dangerc` (the `danger` command) implements the modeling half of [DESIGN.md](DESIGN.md). A `.dg`
file is a Rust program extended with shared state, processes, ghost state and properties. Every
expression, type and helper item is Rust, and `rustc` borrow-checks and type-checks both builds the
prototype emits.

```
./danger check examples/paxos.dg [--feature NAME]... [--fine] [-- --max-states N --no-liveness]
./danger run   examples/paxos.dg [--feature NAME]...
./danger emit  examples/paxos.dg            # writes the generated Rust and prints the directory
scripts/verify.sh [--quick]                 # every example variant, both atomicity modes
```

## Items

| Item | Meaning |
|---|---|
| Any Rust item (`use`, `const`, `fn`, `struct`, `enum`, `impl`, ...) | Passed through to both builds. `struct`/`enum` without a `derive` get `Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord` (and `Default`), because model state must be hashable. |
| `#[model]` / `#[native]` on an item or `proc` | Only in that build. Typical use: small constants for the model, large ones for the native run. `MODEL` is a `bool` constant in both builds. |
| `shared NAME: T = INIT;` | Shared state. `T` must be an atomic-capable primitive (`u8`..`u64`, `usize`, `i8`..`i64`, `isize`, `bool`), an array of one, or `Mutex<T>`. Anything else is rejected: it could be accessed without an interleaving point. |
| `ghost NAME: T = INIT;` | Global ghost state: exists only in the model, erased natively. Any Rust type that is `Clone + Eq + Hash + Debug + Default`. |
| `enum Msg { ... }` | The message type, if the program sends messages. |
| `proc NAME[i in LO..HI] MODIFIERS { body }` | A set of processes indexed by `i` (or `proc NAME { ... }` for one). Modifiers: `daemon` (may block forever; doesn't count as unfinished), `unfair` (excluded from weak fairness), `unordered` (its mailbox reorders arbitrarily; default is FIFO per sender). |
| `invariant NAME { expr }` | A state predicate checked in every reachable state. |
| `property NAME: { P } ~> { Q };` | Leads-to. `forall i in RANGE: { P } ~> { Q };` instantiates per index; `always eventually { P }` is `true ~> P`. |
| `refines NAME { type = A; map { expr } init \|a\| { bool } next \|a, b\| { bool } }` | A TLA+ refinement mapping, checked on every transition: `map` must send the initial state into `init` and every step to a `next` step or a stutter. |

Inside `invariant`, `property` and `map`, every shared and ghost global is in scope by name, and every
process set is a slice of its locals: `worker[0].at("cs")`, `node.iter().all(|n| !n.active)`,
`consumer[0].done()`. Mailbox contents are deliberately not in scope (a predicate that reads them
would observe sends that the reduction moves).

## Statements in a `proc`

| Statement | Interleaving point? | Native build | Model |
|---|---|---|---|
| `let x: T = load S;` / `load S[i]` | yes (N) | `S.load(SeqCst)` | read |
| `store S = e;` | yes (N) | `S.store(e, SeqCst)` | write |
| `let ok: bool = cas S, old, new;` | yes (N) | `compare_exchange` | |
| `let prev: T = fetch_add S, v;` (`fetch_sub`, `fetch_or`, `fetch_and`, `swap`) | yes (N) | the RMW | |
| `lock M { ... }` | acquire: yes (R) | `Mutex::lock`; `M` names the data inside | blocked while held; unlock joins the step (L) |
| `let m: Msg = recv;` | yes (R) | blocking receive | blocked while the mailbox is empty; picks a sender's head |
| `let m: Option<Msg> = recv_timeout;` | yes | receive with a 20 ms timeout | either a message or `None`, nondeterministically |
| `send to, msg;` / `send lossy to, msg;` | no (L) | push to the mailbox | delivered; `lossy` may also drop it |
| `let x: T = choose lo..hi;` | no | random | every value |
| `ghost { ... }`, `ghost let x: T = e;` | no | erased | runs atomically with the step |
| `assert e;` | no | `assert!` | a violation with a trace |
| `label NAME;` | yes | nothing | names the point for `.at("NAME")` |
| `if`, `while`, `loop`, `for x: T in lo..hi`, `match`, `break`, `continue`, `return`, any Rust statement | | | |

The compiler places step boundaries; you never write them. A step starts at an interleaving
point and runs local code, ghost code, sends and unlocks until the next one: `(R | N) L*`.
`danger check --fine` gives every send and unlock its own transition instead, and
`scripts/verify.sh` requires both modes to agree on every example.

## Rules the compiler enforces

* A shared atomic may only be touched by the operations above; a `Mutex` only inside `lock`.
* Ghost state may not flow into real code, and ghost code may not assign real variables.
* A `let` whose scope contains an interleaving point needs a type, because the variable becomes
  part of the model state. A local must hold a value at every interleaving point: use `.take()`
  rather than moving out of it. This is the same rule as a variable held across an `.await`,
  enforced by `rustc` on the generated state machine.
* `break`, `continue` and `return` may not leave a `lock` block.
* Prototype limits: `match` and `if let` may not contain an interleaving point (compute a value,
  then branch with `if`); at most 64 processes; SC atomics only.

## What the checker reports

Exhaustive BFS over the reachable states (fingerprints only; counterexamples are replayed from the
initial state, so they are shortest):

* `INVARIANT VIOLATED`, `ASSERTION FAILED` (including any panic in the step: overflow, indexing,
  `unwrap`), `REFINEMENT VIOLATED`, `DEADLOCK` (no process can move, and some non-daemon process is
  unfinished or some process waits on a lock);
* `LIVENESS VIOLATED`, with a lasso: a prefix and a cycle that repeats forever. Fairness is weak
  fairness for each process (except `unfair` ones) and strong fairness for receiving from each
  sender, so a message cannot be overtaken forever. The assumption is printed with each run.

Every trace step names the process, the source statement it moved from and to, and every
variable that changed.
