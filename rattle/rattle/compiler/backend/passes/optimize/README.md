# The MIR optimizer

It rewrites a crate's MIR to better MIR, which any backend can compile. A `Budget` says how much it may do.

## Steps

1. **Summarize.** `rattle bodies` writes each function with its size and its calls (`../../bodies`).
2. **Plan.** One serial step follows those calls from the crate's own functions, and picks the *instances* to make. An instance is a generic function at closed arguments.
3. **Rewrite.** Each function is optimized on its own, in parallel, after the callees that it may inline.

Shared generic code is left as it is, so specializing is never required. Polymorphic recursion, types that are too large, and whatever the budget doesn't reach all call the shared code. The first few instances of each function below a call from code that isn't generic don't count against the budget (`src/heuristics/allowance.rt`). A recursion is polymorphic if a function's arguments keep growing around earlier ones (`src/terms/embedding.rt`).

Each crate makes its own instances, under ids of its own. So the linker knows nothing of them.

In a build of the whole program (`../../build`), all the crates are optimized as one, and only what `main` and the statics reach is compiled. Each instance is then made once, but any edit repeats the whole step.

## Passes

| Pass | What it does |
|---|---|
| `specialize` | Substitutes generic arguments and resolves methods. A coroutine comes as the plain function that `../common/resume` writes |
| `resolve` | Gives the function that reads a trait's constant its value, or a load of its static, once the impl is known |
| `separate` | Gives each value of a reused temporary or parameter its own local, at the start and after loops are written out |
| `inline` | Copies in a callee that has already been optimized. One with a shuffle by a vector comes in only if its parameters may tell the indices. If they stay unknown, O3 declines the caller. Those that ask always to be inlined, and small ones that step a loop's variable, may add eight times the caller's size, on top of its fuel. A large one stays a call on a way that seldom runs |
| `propagate` | Forwards copies, constants and addresses, folds branches, writes out short loops, folds vectors of known integers, and names a shuffle's indices once they are known and below 128 |
| `sweep` | Drops unused assignments |
| `pick` | Turns a load at an index into a load for each index, where that lets `promote` take an iterator over an array. A function is optimized again without it if a long loop stays around such a load |
| `promote` | Moves a variable from the stack into locals: one for each field that is stored to, and one for a part that is only read inside. An array of more than four elements, or of one word, that a variable indexes stays in the storage. Without `pick`, two elements are enough. So does a variable whose whole moves would go through many more parts than it has accesses |
| `split` | Gives each field of a struct or an enum its own local, unless the value mostly moves whole, or nested enums would multiply the parts. It stops once it has added three locals for each other one |
| `control` | Removes blocks and threads jumps |

The last six repeat for a few rounds. At O3, `inline` and those rounds may run a second time, on the calls that the first time put off or brought in. What to specialize and inline is chosen in `src/heuristics/`. A call that seems to run too seldom for what it adds stays a call (`src/heuristics/odds.rt`), unless it is lent a loop's variable. A rewrite lists each function after its first caller (`src/waves/order.rt`), and the executable keeps that order.

The plan puts each function in a wave after the callees that it may inline. A function sees the results of all earlier waves and of no other, so the output shouldn't depend on the threads. That isn't proved. O3's passes have read what a worker's earlier function left in their tables, which gave different but correct code from one build to the next, and more such bugs may remain. `--threads 1` fixes the order. It waits only for those that it asks for (`src/waves/view.rt`). At O3, each function that still calls in a loop then gets one more run, unless it is a large part of a large program, or large for the calls that it would inline. That run is short unless the function is small and `promote` finds work. It starts from its own result, sees the first result of every other, and knows how many calls of each are left (`src/waves/left.rt`).

One walk over each new function (`src/waves/measure.rt`) gives its price, its frame and the functions that it names, which `src/checks/` checks. A limit on its frame is only a heuristic. A large function (`compiler/limits`) has a limit on how far its locals grow: those of over four words to twice the bytes of all, and all of them to eight times, or twice past 8 MiB. So its later tries don't `separate`. If O3 declines a function whose locals have multiplied, or keeps too many of them in its frame, the build optimizes again, and treats that function as large, with twice as its limit. One that still misses it stays as it was written. The rewrite lists each function that fails its last try with the reason (`Missed`), for the build's notes. If it is an instance, the rewrite starts over without it.

At O3, `devirtualize` makes a call direct once inlining shows its table, and the passes then run again.

Four passes have folders of their own: `../prune/`, `../statics/`, `../atomics/` and `../recursion/`.

## Inlining under the compiler's theorem

An executable built from an inlined copy of some MIR is `IsBuiltFrom` the original, at the same `CompilationConfig` and `RuntimeConfig`. So it keeps traces, exit codes, termination on fair runs, the limits on requests to Linux, and it panics only where the original does. It may overflow its stack where the original's executable doesn't, since that statement lets any call overflow, and only heuristics limit a frame. Neither that statement nor MIR's meaning changes.

`../common/theory/` has the relation and its theorem. `rewrite` is proved to keep to it (`IsRewrite`), with `plans/` for `promote`, and `../../build` builds executables from that.

## What an inliner has to ensure

`AreDerived`, in `../common/theory/src/Optimized.antt`, leaves the choice of calls to a heuristic.

A function that builds no tables may come to build some, and so run out of them as it starts. The original may run out of stack there, and both show as an overflow. A status for each kind would break this.

A chain of passes has these limits.

- **A shared generic function stays as it is written,** and so does a function with a `with_witness`.
- **A pointer or a table keeps naming the generic function.** Only a call through a local that always holds the same one becomes direct. With `specializes_pointers`, a rewrite also makes and lists the instances that they lead to, for a link to declare. A function with no generic parameters declares those that it points to as it first runs, and the program's start declares the rest.

## The theorems

| Theorem | Where | What it says |
|---|---|---|
| `optimizing_composes` | `../common/theory/src/Proofs/Optimized.antt` | On any target and for any chain of passes (`AreDerived`), if the original is safe then so is the copy, and the original allows all that the copy does |
| `optimizing_needs_no_more` | `../common/theory/src/Proofs/Optimized.antt` | The copy gets to no call of the platform that the original can't get to (`NeedsNoMore`). Each later pass has the same theorem |
| `optimized_build` | `../common/executable/lemmas/Theorem.antt` | `AreOptimized` and the result's `IsBuiltFrom` give the original's |
| `routines_are_tame` | `../common/routines/src/Tame.antt` | An `asm fn`'s code meets `IsTame`, which is what these theorems ask of foreign code |
| `returns_seven` | `../../build/theory/tests/lemmas/Inlined.antt` | One verified, terminating program meets every premise but the backend's |

The tests refuse three wrong copies. One that adds an endless loop or a panic shows behavior that the statement forbids. One that drops a store is only shown to break the relation's rules.

## Other passes

- **Specializing direct calls is covered,** as a rule of the same relation, and so is devirtualizing.
- **Reading a trait's constant at a known impl is covered,** by `../common/theory/src/Constants.antt`. A scalar becomes its value, and anything else a load of its static, whose fields are left to `../statics/`.
- **Propagating, splitting and threading jumps are covered,** in any order and any number of times. Only a function's last version has to keep to the limits.
- **Removing storage doesn't fit.** This is argued. Nest three unused variables of the largest size around an `unreachable`. The original can only abort, since the third has no address, but without them it faults.
- **Moving a variable's loads and stores to locals is covered, if its unused `with_storage` stays.** Both programs then have the same addresses. `main`'s arguments and the system calls may not name a block of their own.
