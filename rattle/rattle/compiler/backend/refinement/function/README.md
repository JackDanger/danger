# What a backend proves

`Implements` is the statement about one function. It isn't trusted. Read `Function`, then `Simulation`, and the rest as they mention it.

## Big ideas

- **A backend's proof is about one function on one thread.** It runs MIR and the code side by side, each with ordinary memory. It never sees a store buffer, a view, Linux or a callee's code.
- **MIR goes first.** Code may touch a shared byte only if MIR has since the thread last synchronized. Until the next time, an optimizer may move, merge, split and drop accesses.
- **The two memories agree where the thread synchronizes.** That's at each call, atomic, fence, thread local and cast from an integer to a pointer.
- **`../threads` deals with threads, once for all backends.** The linker has to supply the routines that call Linux.

## How each feature fits

| Feature | How |
|---|---|
| Inlining | MIR enters the callee and the code doesn't. The proof then depends on that callee's body. |
| Specialized code in a table | The image lists a callee's instances, and MIR chooses one of them or the callee just after the call. So only the code at the entry knows which one runs. |
| Frames | They may have any size. The code checks the stack, and may abort wherever MIR asks for some. |
| Tail calls | A call is just a state at the callee's first instruction, with any return address. |
| A variable in registers | Its stack block gets an address that x86 doesn't have, and no pointer to it may leave the function. |
| `asm fn` | Its machine code has no MIR. Its tree reads its arguments' bytes and runs its instructions, and faults where they go wrong. |
| The cache of witness tables | It's outside MIR's memory, and is written only by locked updates. Its loops have to be bounded. The code may abort wherever MIR asks for tables. |
| `fetch_or` and the like | On x86 they're loops of compare-exchanges in MIR too, so each try is an ordinary atomic. |
| Thread locals | Each is at a fixed offset from the thread's pointer. |
| Coroutines | Resuming one is an ordinary function. |
| Foreign code | It would be assumed to implement its tree. Real libraries don't, as they make system calls of their own. |

## Limits

- Each of MIR's atomic steps is one instruction.
- Code can't load a byte that MIR hasn't, or move an access across an atomic. Rules for those can be added without changing a backend's proof.
