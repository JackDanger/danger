# Typed bodies

A typed body is what elaboration hands to the borrow checker, the proof generator and lowering. It's MIR's structured control flow with the source's types, places, moves and names. Start with `specs/Syntax.antt`. `specs/Meaning.antt` says which typed body the Rattle types in `src/` stand for, and `compiler/lower` is proved to give its MIR, if `known` admits it.

## Big ideas

1. **A body means the MIR that it lowers to.** `specs/Lowering.antt` defines that one statement at a time. It reads no lifetime and runs no analysis, so a bug in the borrow checker can't change what a program means.
2. **Elaboration writes every drop.** A drop always runs, unless its place is *flagged*. Then a write sets the flag, a move clears it, and the drop tests it (`specs/Moves.antt`). The borrow checker refuses an unflagged drop of a place that may be empty, and a value that is left undropped.
3. **Nothing is left implicit.** Every temporary, reborrow and coercion is a statement, and every bound has a witness. No later pass runs the trait solver.
4. **It lines up with MIR.** Variable *n* is local *n*, each compound type that it stores and each generic argument that it passes is one of MIR's terms, and exits have the same depths. A *point* is a statement's number in written order, and it lowers to a few adjacent MIR statements.
5. **A type is an index into its item's table.** Inferred lifetimes are left blank, and the borrow checker numbers them by position, so equal types share an entry.

## How source is written

`reference/src/Elaboration` has the rules for temporaries and captures. A `match` on only a variant or a literal reads it once, whatever a guard writes through a raw pointer. Another `match` may read a place again after a guard that runs code, and so see such a write. That is refused only where it is plain to see: if the subject is behind a raw pointer, or `&raw` or a cast takes its own variable's address. A derived `clone` copies a type that derives `Copy` and has no type parameter, even if `Copy` is in a later `#[derive]`.

| Source | In a body |
|---|---|
| Patterns, `if let`, `?` | Nested `switch`es and `branch`es, which `exit` to a shared arm. A binding is a move, a copy or a borrow. |
| Moving out of a struct | Each field has its own drop. It is refused if another crate's private fields would be left. |
| Moving out of an enum with several variants, or a struct with a written `Drop` | `unpack` empties the whole and fills its fields. |
| A linear value | It has no drop, and the borrow checker requires a move. |
| `*r = value` | `replace`, which needs no flag. |
| `v.push(v.len())` | A `reserves` note, the other arguments, and then the borrow. If an argument assigns a pointer on the way to `v`, or that way has a raw pointer, the borrow comes first. |
| `slice[index]` | A place. An index past the end faults. |
| `do .. finally` | The block is written at each way out, like a drop. |
| A closure | A struct that is generic in its captures, and a separate body. That body has a lifetime parameter for each lifetime in the struct. |
| `Box`, constants | Calls of library functions. |
| Atomics, raw loads and stores, system calls, operations on vectors | Calls of intrinsics, which lower in place. |
| `&[T]`, `&dyn T`, `Box<dyn T>` | Library structs of two words. Every type has a size. |
| `pin x: T` | An `owning_pinned` reference. Type checking enforces pinning. |
| `self` | By value, except that `Drop::drop` takes an `owning` reference, as does the shim that a `dyn` lists in place of `FnOnce`. |
| `impl Trait` | In a parameter it is a type parameter. In a result it is a name for the real type, as is each associated type that it leaves open. A `return` gives a value of the real type, and the names are replaced after borrow checking. |
| `await` | One statement, which lists the variables that outlast it and the drops that cancel it. |
| `prove!`, ghost arguments, loop invariants | The first is a note. Proofs attach the others to a point, by its name. |

`Ranged::new` tests a body's ranges, exits and scopes (`specs/Ranges.antt`), refuses only what lacks them, and its readers can't fail. `RangedCoroutine` does the same for a coroutine's frame, and `has_names` tests names apart, for those who read them. `Ranged::in_range` tests the ranges alone, and `are_bodies` then tests exits, scopes and what the borrow checker needs of typing (`specs/Typing.antt`). For a body that is to be lowered, one pass over the places and one walk of the statements test all that, with what lowering needs (`specs/Structure.antt`). `is_structured` tests that alone, `is_planned` adds a coroutine's frame, and `specs/Checking.antt` gives the part of that on places, flags and `await`s.

That is less than `specs/Checking.antt` states. Some of its rules, such as `may_keep`, `take_turns`, `can_empty` and `is_local`, are neither tested nor proved, so `elaborate` is trusted to keep them.

`Writer` writes a body, and can't fail: its callers prove what each call needs (`specs/Writer/Writing.antt`, `specs/Writer/Levels.antt`). A caller that also proves each handle in range, a target for each exit and each variable in scope gets what `Ranged::new` tests from `finish` (`specs/Writer/Fitting.antt`, `specs/Writer/Leading.antt`, `specs/Writer/Seeing.antt`). Only `tests/scribe/src/paid.rt` does so yet.

`tests/specs/` has the hardest functions of six programs in this form, and wrong bodies. A span counts from the start of its item, so editing another item changes no body.

`tests/specs/Runs` runs lowered bodies on MIR's machine, and checks the order of their drops.

## Not here yet

- No spec here says how source becomes a body, or how types, impls and statics lower. Contracts are proved of the MIR, so a misplaced drop can't make a false contract hold.
- Which variable each name in a clause means is decided with the clauses, and that step is trusted.
- No test here runs MIR's type checker on lowered bodies.
- `for`, `Index`, operator traits and C function pointers have no form.
- A `dyn_method` can't take `self` by value, except for `drop` and the shim's `call_once`. Lowering passes a pointer, so such a call faults. Elaboration opens the `dyn` instead (`specs/Opening.antt`).
