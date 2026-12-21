# Typing rules

These lemmas prove safe code, one for each rule of a derivation. `../checker` proves once that the derivations it accepts follow from them. A proof by hand can use them too, as `tests/src/ByRules.antt` does.

## Big ideas

1. **A context is the borrow checker's state.** Each variable has a tree of the loans that *may* be out, and of what may be moved (`Loans`). A rule's condition is the borrow checker's, and it computes. A join only adds to the tree, so it needs no cases.
2. **A lent place has the value that it will come back with.** A value is a function of the last values of ghost names, and a fact is an observation about them (`Values`). Giving up a `&mut` adds the fact that its last value is its current one. Ownership never depends on a last value, so there are no prophecies.
3. **Between statements no borrow is open.** A `&mut` whose parts are lent is *parked*: closed with contents that will be whole by the time its lifetime ends. So lifetimes end in any order, and a context is a formula that a coroutine can store.
4. **A `&mut` to a broken value has a guard.** While something behind it is moved or its invariant may not hold, the guard keeps its lifetime from ending (`Rules/Lending/Guards`).
5. **Shared loans are pushed down to the leaves.** Each leaf is lent to an atom of its own, which lasts as long as any loan of it does. So a whole and a part can be shared at once, and either loan can end first.

## Reading order

| | |
|---|---|
| `Loans`, `Values`, `Context` | What is known at a point. |
| `Entry`, `Givens`, `Items/Stages` | From a function's goal to its first context, and what it may assume. |
| `Rules/` | The rules. A statement starts a `Cursor` at a variable, takes a step for each projection, acts, and leaves. |
| `Scalars`, `Rules/Vectors/Lanes` | What a goal sees of each operator and cast, on a scalar and on a vector. |
| `Holder`, `Holders/`, `Skeleton` | What a partly lent place owns. |
| `Cells` | How a static that holds a cell starts. Its definitions are in `../generated/src/Statics`. |
| `Shape`, `Shapes` | The first value of a hidden type, and its crate's proof that one is owned. |
| `ByHand` | For unsafe code that returns a `&mut`. |

`compiler/proving/proof-terms/README.md` lists what is unsupported.
