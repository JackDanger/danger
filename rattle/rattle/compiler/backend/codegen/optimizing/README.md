# O3

O3 compiles one function at a time from MIR to x86-64, through two IRs called Mid and Low.
`../../passes/optimize` specializes and inlines first, and `../../build` builds the executable. `rattle build -O3` calls that, and so does a verdict with `-O3`. The code has the same ABI as the baseline generator's.

| Folder | What it has |
|---|---|
| `../common/interface/` | The theorem about one function, and what each half proves. Read its README first |
| `../common/graph/` | What lowering gives the optimizer, and what that means |
| `homes/` | A search for where each large local lives. `lowering/` checks the plan, and falls back to one that shares nothing |
| `lowering/` | MIR to Mid. `../common/tracking/`, `../common/rules/` and `../common/lanes/` have the theory for its proof |
| `../common/words/` | What operators on integers compute in words. `../quick` cites it too |
| `ir/`, `run/`, `assumed/` | Mid and Low, what it means for a function of either to run, and what the passes assume |
| `passes/` | The passes from Mid to Low, and the crate that runs them. `x86/` has those for x86-64, and `theory/` their lemmas |
| `emit/` | Low to bytes. `emission/` has its theory |
| `pipeline/`, `src/` | Join these into `optimize` and `compile` |
| `../common/refinement/` | The halves add up to the theorem. Its tests meet each half and refute wrong code, with `../common/witness/` |
| `support/`, `pages/` | Sets of bits, sorting and wrapping arithmetic, and tables of zeros |
| `worker/` | The passes' tables: 7 GiB of addresses for each thread, of which a function touches little |
| `tests/` | Bounds on how much of some generated programs is compiled, on the code's size and on frames, runs against the interpreter, the code that each rule has to give, and the notes on functions that fall back |

## What is proved

`compile` ensures `IsCompiled`: if it gives code, that code does what the function's MIR does until that faults. It may abort wherever MIR asks for stack or for tables.

- **It may decline, run out of memory or not end.** Only `tests/` bounds how often it declines.
- **A call just before a return may be a jump,** if the caller needs nothing in its frame anymore. It needs no check of the stack, and the caller is then gone from it. So an endless recursion may spin at O3 where it aborts at O0.
- **A frame is set aside whole,** with room for every branch, where a way through the function first needs it. A function checks the stack as it starts, or before its calls if its frame is small. So a program may overflow the stack at O3 and not with the baseline generator.
- **The theorem is about a linked function** (`IsLinkedFor`) and a direct call. A call through a pointer goes by the baseline generator's thunk.
- **The processor is the x86 model,** at the version that the build takes, with the features of x86-64-v3.

## What it leaves to the baseline generator

- A `with_witness`, and a constant that is read from a witness.
- MIR that is ill typed.
- Shared generic code whose borrowed values may have moved, that has over 4,096 values or variables of open types, or over 512 borrowed ones in scope at once.
- A function that assigns a pointer to its own storage or has a label inside storage.
- Vectors of `bool`s or pointers, with over 64 lanes or a generic count, masked and scattered accesses, `shuffle_by`, masks of `bool`s, masks of bits outside `select`, intrinsics in lanes, folds by other operators than sums, differences, products, extremes and bits, and SHA-256.
- Carryless products, MIR's `Minimum` and `Maximum` of floats, atomics on floats, and the less common operations on 128-bit integers.
- A frame of 2 GiB or more, a call or a function with over 256 words of arguments, a shared function that takes 255 on the stack, and a function that outgrows a table or fails the check of selection, allocation or emission. If an optional step fails its check, only that step is dropped. The tables hold 500,000 blocks and 2,000,000 instructions (`compiler/limits/optimizing`). We have seen them fill with 2,000 values live across a loop of 2,000 statements with checks.

In a proved build, such a function gets code only if that backend's proof covers it (`unproved` in `../baseline/src/codegen.rt`). It leaves out vectors of generic lanes and folds by comparisons, and then the build fails as `Unproved`.

## Speed

Only `examples/zlib/benchmark` measures this backend. Functions compile in parallel, and `passes/src/options.rt` lists the optional passes. All are on.

The last stores to a local storage are dropped only if it has at most 256 bytes. Mid can't say that storage has ended, so lowering stores a word that may hold anything to each of its words, up to that size.

## Origin

The tree's `NOTICE` says what this is adapted from, and this folder's covers the passes.
