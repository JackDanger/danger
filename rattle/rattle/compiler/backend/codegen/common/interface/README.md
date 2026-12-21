# What O3 proves

`IsCompiled` is the statement about one function. It says of O3's bytes what the baseline generator's theorem says of its own, for a direct call on x86-64-v3. `../../quick` ensures it too.

## Big ideas

- **Two halves meet at a boundary.** Lowering takes MIR to a function of Mid, and the back end takes the last function of Low to bytes. `Boundary` says what the processor holds where such a function starts, calls and returns.
- **Any refinement may go between them.** `../refinement` proves that.
- **What synchronizes is a call.** So are atomics, thread locals, casts to pointers and reads of a table that may be unfilled.
- **Either side may stand still for a while.** A step of Low may take no instruction, and a call of Mid no step of MIR.
- **Shared generic code has a wrapper,** which is part of lowering's half.

## Reading order

| Read | What it has |
|---|---|
| `Compiled` | The theorem, and what each half ensures |
| `Instance` | What the code asks of its table, and finds there |
| `Names`, `Held`, `Frame`, `Boundary` | What a graph's numbers mean, the bytes that Mid may touch, the stack, and the states at calls |
| `Emitted` | The back end's half |
| `Lowered` | Lowering's half |

## Limits

- A function's frame can't grow while it runs, so the variables of a `with_witness` have no place.
- The theorem doesn't bound the stack. It allows an abort wherever MIR asks for stack or tables. The back end's half allows one only as a function starts, or in place of a call of a function.
