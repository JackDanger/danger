# Dropping what `main` can't reach

An executable built from a pruned copy of some MIR is `IsBuiltFrom` the original. It can come before or after any other pass.

`pass` has the pass, which `../../build` runs on a whole program.

## What goes

`Reaches`, in `theory/src/Reaching.antt`, starts at `main` and at every static. It follows each id in a function, type, impl or thread local. The pass keeps what is reached, and nothing else.

- **An impl keeps all its methods.** That covers shared generics and `dyn`, since a witness can only be made by code that names its impl.
- **A method that nothing selects loses its code first.** `hollow` finds what is used, where an impl's method counts only if used code selects its trait and index, and tests that this set names and selects nothing else (`Covers`, in `theory/src/Hollowed.antt`). Every other function becomes an empty one, to which a table may still lead. Pruning then drops what only those reached.
- **So do the methods of an impl that only a type names, and never mentions** (`theory/src/Fields.antt`). A coroutine's frame names the impl of each method that its code calls, even once that call is inlined.
- **Every static keeps its id and its place.** It takes addresses that the program could otherwise be given. The tests have a program that is safe only with its unused static.
- **A static that nothing names loses its bytes first.** `vacate` finds what is used, where a static counts only if used code, a used impl or a used static names it (`Shows`, in `theory/src/Vacated.antt`). The first of the others becomes zeros with room for them all, and the rest become empty. It needs two such statics, since the proof swaps them to show that no system call names one.
- **Any foreign code `IsTame`,** since other code could call anything.

## The theorems

| Theorem | Where | What it says |
|---|---|---|
| `pruning_composes` | `theory/src/Proofs/Theorem.antt` | On any target, if the original is safe then so is the copy, and the original allows all that the copy does |
| `pruned_build` | `executable/lemmas/Theorem.antt` | `ArePruned` carries `IsBuiltFrom` back to the original |
| `hollowing_composes`, `hollowing_builds` | `theory/src/Proofs/Theorem.antt`, `executable/lemmas/Hollowed.antt` | The same two, for a copy with emptied functions |
| `hollow` | `pass/src/emptying.rt` | It doesn't panic, and what it gives meets `Hollows` |
| `vacating_composes`, `vacating_builds` | `theory/src/Proofs/Theorem.antt`, `executable/lemmas/Vacated.antt` | The same two, for a copy with emptied statics |
| `vacate` | `pass/src/vacating.rt` | What it gives meets `Vacates` |
| `prune` | `pass/src/walk.rt` | It doesn't panic, and gives crates that meet `Prunes`, unless an id is used twice |

`Prunes` is in `executable/specs/Pruned.antt`, and `pruning_builds` carries `IsBuiltFrom` back through it.

The tests have a safe program that reaches functions through a witness, a `dyn`, a static, a pointer and a shared generic. Without any one of them, or without the impl, it faults. A copy that keeps too much, changes `main` or a method, or drops a type is only shown to break the relation.

## The proof

Both programs run in lockstep over the same memory, but for the blocks of emptied statics, which no pointer names. The original starts with those inside the zeros (`theory/src/Proofs/Machine/FirstMemory.antt`). Everything that a thread can get hold of is made of used items (`theory/src/Proofs/Live.antt`), and on those the two programs agree. What is reached is one such set, with every method selected.
