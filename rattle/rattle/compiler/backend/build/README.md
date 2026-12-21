# Building an executable

`build` takes proved crates to an executable that `IsBuiltFrom` them. A `Config` picks its stages, and the theorem (`specs/Build.antt`) holds for every choice. Dev, the default, and O3 are presets. With no verdict, only `rattle build -O3` calls it. The other builds compile objects (`objects`), which no theorem covers.

| Stage | Dev | O3 |
|---|---|---|
| Passes | None, but for a verdict prune items and methods | Prune items and methods. For a whole program, fold loads of statics. Empty the statics that nothing names |
| Optimize | For a verdict, rewrite the library's plain functions as O3 does. Then specialize and inline, within its fuel | If no thread starts, make atomics plain. Then rewrite, turn recursion into loops, fold and prune |
| Generate | Quick, and for a verdict optimizing for the library | Optimizing |
| Link | Link and compare | The same |

Both leave a function that they can't compile to the baseline generator. `Config::baseline` prunes and then uses only that one, for bootstrapping and testing the compiler.

## Big ideas

- **A dev build runs its last three stages as one.** The specializer hands each function straight to the generator, since writing MIR between them would slow the build.
- **A verdict's dev build offers the library to the optimizing generator:** its plain functions, and its instances whose arguments name none of the program's types and no order. Both generators ensure the same of a function, so the choice needn't be trusted. What that one declines stays with the quick one.
- **`build` tries again with less if it fails,** in the order of `Config::give_up`. Builds of objects have shorter ladders of their own.
- **One run of the MIR optimizer gives a `Rewrite`,** which records all that it read. What it ensures (`IsRewrite`) holds in any program that has those items.
- **`apply` checks that runs fit** the proved crates and each other. So a whole program is one run, and crates that are optimized apart are several.
- **The last step compares.** It works out the MIR that the executable has to be the code of, so hints, plans and object files needn't be trusted.

O3 can also run a crate at a time (`src/steps.rt`). Each crate is rewritten, folded and compiled, and `executable_from` compares after the link. Its atomics stay, since a crate above it may start a thread.

| Folder | What it has |
|---|---|
| `../passes/optimize/rewrite/` | `Rewrite`, `IsRewrite` and `Applies` |
| `../passes/optimize/apply/` | The checks that give `Applies` |
| `theory/` | Runs that fit make an optimized program. Its tests meet `IsRewrite` once and refute two wrong runs |
| `beside/` | What both optimizers' builds ensure when they link code that has no MIR, such as an `asm fn`'s |
| `assembled/` | The theorem of a program with an `asm fn`, from that and its verdict |
| `../passes/common/evidence/`, `lanes/` | Carry a fact out of a thread, and compile on several threads, which take the largest parts first |
| `specializing/` | A dev build's stage, which specializes and compiles each function at once |
| `objects/` | Compiles a crate at a time, with no theorem |
| `src/` | `Config` and `build` |
| `tests/executables/` | Bounds on how much is changed and on the code's size, and runs |

## Limits

- A build may fail, run out of memory or not end.
- Only tests run `executable_from`, the last step of a build in steps.
- `Built` lists each function that a pass gave up on, and each try that failed.
- Changing nothing meets every contract, so only `tests/executables/` rules that out.
