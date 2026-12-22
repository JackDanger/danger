# Plain accesses in a program with one thread

In a whole program that never starts a thread, a `swap`, `fetch` or `compare_exchange` of an integer may become a load, some arithmetic and a store. The executable is still `IsBuiltFrom` the original.

`pass` has the pass, which `../../build` runs at O3.

## What a pass has to ensure

`IsMadePlain`, in `theory/src/Plain.antt`, has the three shapes.

- **No function spawns, and any foreign code `IsTame`.** So unreachable functions should be dropped first.
- **The type is a written integer.** A new local of a generic type could lack a layout.
- **A function with a `with_witness` gets no new locals,** since that scope's variables are numbered on from the function's.

## The theorems

| Theorem | Where | What it says |
|---|---|---|
| `making_plain_composes` | `theory/src/Proofs/Theorem.antt` | On any target that aligns integers to at most their size, if the original is safe then so is the copy, and the original allows all that the copy does |
| `whole_chain` | `executable/lemmas/Chain.antt` | Pruning, this pass and the optimizer carry `IsBuiltFrom` back in turn |
| `make_plain` | `pass/src/program.rt` | It ends, and gives crates that meet `ArePlainCrates`, unless a function spawns |

The pass's contract is in `executable/specs/Pass.antt`. It lets a function stay as it is, so the tests fix what the pass has to rewrite.

## The proof

The two programs run in lockstep, but the original pauses while the copy loads. One thread has seen all its own accesses, so an atomic reads what memory holds. A `compare_exchange` compares bytes and its copy compares integers, which agree because memory holds only numbers below 256.
