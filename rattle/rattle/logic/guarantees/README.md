# What is proved of a program

A proved program comes with one statement, `IsVerified`: its crates pass MIR's type checker, and the linked program keeps `main`'s claim. This library defines that using only MIR's semantics. So a mistake in the logic, or in any other contract, can't make it false, unless `main`'s clauses cite it. A program that runs an `asm fn`'s machine code has [`IsVerifiedWith`](../routines/README.md) in its place, which says the same with that code in the program.

## Big ideas

- **Every run is defined.** There is no undefined behavior, under any schedule, any placement of memory and any answers from the kernel.
- **A claim is a function of the program's input,** which the platform's loader adds as statics, and holds for all that it can start with. On Linux that is the arguments and environment, so reading them is no system call.
- **`always` holds at every moment.** It is about the system calls so far, so it also covers a run that aborts or never ends.
- **A system call is a request and then a reply.** Other threads may run in between, and an exit has no reply, though `always` sees its request. Most claims read only the calls that have completed, through `calls_of`.
- **`ensures` holds at the end.** Returning from `main` and exiting are held to it alike, since nobody outside can tell them apart. A call that stops the program has to be an exit: it sends nothing, and its one argument is the status.
- **No system call but `report` is special.** A claim sees each one's name, arguments, buffers and result, and says for itself what it takes `read` or `write` to mean.
- **A claim can rule out a panic,** but not running out of stack.
- **A panic shows its text by one system call, `report`,** which each platform defines. The type checker demands a panic right after it, so that is part of `IsVerified`, and not of `IsCorrect`. A claim that may panic doesn't see reports, and if it is total it assumes that they return (`apart_from_reports`). Any other claim sees every call.
- **A claim may have a limit,** which says which system calls a run may request, and whether it may abort for lack of heap. An allocation that reports failure may still fail.
- **A total claim says that the process ends,** provided that the run is fair. Any system call may block forever. The claim states its other assumptions: which calls return, and which happen only finitely often. The compiler's claims assume only that a report returns, and only if they may panic.
- **It also says that every thread returns,** even if `main`'s return didn't stop the others, unless the claim says that it detaches. So no threads deadlock. If the claim assumes that a call returns, no proof checks that the program doesn't make it wait for itself.

## Reading order

| File | What it says |
|---|---|
| `Verified` | The statement |
| `Guarantee` | Claims, and what it means to keep one |
| `Limit` | What it means to keep within a limit |
| `Calls` | A trace's completed calls |
| `Crates` | Which program some crates make up |
| `Typed`, `Index` | That each crate passes [MIR's type checker](typecheck/README.md). |

Those are trusted, as are the table of system calls that a program is linked with, and its loader, which are in `../linux/{calls,inputs}`, and the rows and constants that `../linux/table` copies from the model of x86-64 and Linux. So are how the compiler reads `main`'s clauses, whatever they and that reading cite, such as `../generated/src/{Prelude,Source/Claims,Logic/OneTriple,Logic/Special}.antt` and `../descriptions/src/Io/{Launched,Sessions,Started}.antt`, and how it quotes MIR, in the terms of `../generated/src/Terms.antt`. That AnTT checked this statement, of the MIR that is compiled, rests on the compiler's prover and its facade over AnTT. AnTT checks `src/Proofs/` and `tests/`, which has wrong programs that the statement rejects.

## Limits

- **A program that always runs out of heap or stack meets any `ensures`,** with no panic, and terminates, unless its limit bans the heap's abort and that is how it fails. One whose allocator gives up without asking for memory is an example. So is endless recursion if each call keeps a local in memory, since the addresses run out. The same goes for a program that uses a type that is too large, or nested more than `max_type_depth` deep, or enters a function that has a local of such a type, even in a branch that it doesn't take. Generic code can build such a type at run time, so the type checker can't refuse it. The statement names the build's `CompilationConfig`, and a smaller depth makes it say less.
- **The compiler's total claims assume nothing of any system call but `report`.** So a program that makes another isn't total.
- A start is shown to exist only for some inputs. Those that don't fit in memory beside the statics have no run, and nothing is claimed of those that the loader rules out, which on Linux take 2 GiB or more.
- No static of the program may point to one of the loader's.
- Only the table says which calls stop the program. If it listed one that takes a number and kills the process, that would pass as an exit.
- A request can take effect and never get its reply, as when another thread ends the program. A claim on completed calls doesn't see it on that run, but does on the run where the reply comes first. `NoIo` sees every request, so it also rules out an exit.
- An exit or an abort can hide threads that are deadlocked. Unless the claim detaches, each thread returns, but an endless chain of spawns isn't ruled out.
- A total `main` that returns while a thread runs forever has to claim `detaches`, and then nothing says that any other thread returns. The compiler says `detaches` only of a partial `main`, whose claim says nothing of its threads anyway.
- Only `main` has a claim. Other functions' contracts are stated in the logic.
- Going past the end of a heap allocation, or using a freed `Box`, needn't be undefined in MIR, so only the logic rules those out. Nothing rules out a leak.
- A claim doesn't see mapping pages, spawning or futexes, which are built into MIR. `IsCorrect` covers foreign code, which only [`IsVerifiedBeside`](../foreign/README.md) links. Foreign code could put a reply in the trace with no request.
- Nothing proves that crates which pass the type checker apart would pass it together.
