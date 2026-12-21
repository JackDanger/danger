# What the compiler proves

> **Notice:** Modified from upstream `anthropics/rattle` by Jack Danger for Danger (2026). See [CHANGES.md](../../../../CHANGES.md).

Rattle's contracts are proven about MIR, but we ultimately care about the executable. This folder defines `IsCompiledFrom`, the theorem that each backend's source proves about a verified build's executable, which carries those contracts down to a process on our model of x86-64 and Linux.

## The theorem

Every fair run of the executable corresponds to a fair run of its MIR, unless the process is killed. Each thread makes the same system calls (apart from the runtime's own for memory, threads, and waiting), requests and replies come in the same order, and both runs end the same way. Since runs can be infinite, this preserves termination and deadlock freedom along with safety, though an overflow counts as terminating.

The theorem only applies to programs whose MIR can't fault, which is what verifying a program establishes, and it doesn't cover programs with foreign code.

## Limits

- **Overflows**: The executable may abort for lack of stack at any call, or for lack of room for generic code's tables. An executable that overflows immediately therefore satisfies the theorem, and only running it shows that it doesn't.
- **Memory and threads**: Linux may refuse a request for either one. The theorem bounds how much the executable asks for, but only as totals over the whole run.
- **Signals**: The process may be killed at any time, and `main`'s `ensures` says nothing about that. A program may also end itself by a signal that kills without a core dump, as MIR's `end_by_signal` does: the runtime unblocks the signal in the calling thread and sends it there, and exits with 128 plus its number if the process survives, as when the signal was ignored at the start. That counts as the program's own ending, not as a kill. Its safety properties hold until it dies for signals like `SIGKILL` and `SIGTERM`, but only until the signal is sent for some others, such as `SIGQUIT` in a program with threads.
- **System calls**: The theorem describes the calls that a program makes and not their effect on the world, such as what a file ends up containing. A call may also hang, unless the claim assumes that it returns.
- **Time**: Nothing bounds how long the executable takes.

## What is assumed

We trust the model of x86-64 and Linux, whose Lean version is tested and assumed to match the antt version that we use. It has a few known or suspected bugs and misses some rare executions. The theorem also makes assumptions about its environment, including:

- The processor is x86-64-v3 with PCLMULQDQ, with AVX-512 if the build asks for it, the kernel behaves as Linux 6.18 intends, and neither one has bugs.
- No thread is starved. Real-time and deadline scheduling policies are allowed, but they can starve a thread.
- The executable doesn't change while it runs, and no uprobe is attached to it.
- No other process has access to a file that the program maps, and the program doesn't change or truncate one through another handle while it is mapped, since MIR's mapped pages keep the bytes that the file had.
- The program doesn't open its own memory through `/proc/self/mem`, open special files such as most devices, or change anything in `/proc` or `/sys`. No proof checks this, and any path could be a symlink to such a file.
- File descriptors 0, 1 and 2 are open at startup.
- No seccomp filter blocks a system call that the program can reach, including the runtime's own for startup, memory, threads, and panics. A filter may block all others, and [DETAILS.md](DETAILS.md#what-is-assumed) has the exact rule.
- The only signals that arrive are `SIGPIPE`, ones that the program has subscribed to, and ordinary fatal ones such as `SIGTERM` and `SIGKILL`.
- The kernel's vDSO `clock_gettime`, which runs on our stack, acts like the system call and uses at most 4,088 bytes of stack.
- If Linux restarts a system call after freezing the process, the call's inputs haven't changed, apart from a time limit. We haven't proven this.
- The program meets the model's condition on newly mapped memory. We prove that threads only use new memory after the call that maps it has returned, with [a few exceptions](DETAILS.md#what-is-assumed), but the argument from our proofs to the model's exact condition isn't machine-checked.

[DETAILS.md](DETAILS.md) has the full lists of assumptions and limits, along with an outline of the proof.

## Reading order

The theorem's statement is part of the trusted base, along with [MIR's semantics](../../../logic/semantics/README.md) and [the claims](../../../logic/guarantees/README.md) that it cites. We recommend starting with these files, and [DETAILS.md](DETAILS.md#reading-order) lists the rest.

| File | Contents |
|---|---|
| [`Behavior.antt`](behavior/src/Behavior.antt) | The observable behavior of a run |
| [`Executable.antt`](linux/specs/Executable.antt) | `IsCompiledFrom` |
| [`Claim.antt`](linux/specs/Claim.antt) | What `main`'s contract means for the process |
| [`Program.antt`](../codegen/specs/Program.antt) | `IsBuiltFrom`, which is what a build ensures (`IsBuiltWithRoutines` with an `asm fn`) |
