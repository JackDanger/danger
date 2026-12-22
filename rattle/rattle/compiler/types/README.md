# Types

This crate has source types, the items that declare them, and their inference. Every pass from name resolution to lowering uses it. Start with `src/head.rt`, and then read `specs/Unify.antt`.

## Big ideas

1. **A type is an index into a table.** Each item and each body has its own table, so threads share no interner, and an item's encoding depends on nothing else.
2. **Types, bounds and witnesses have one form:** a head, its lifetimes and its children. A witness is the evidence that a bound holds. So the trait solver finds a witness just as inference finds a type.
3. **Unification ignores lifetimes and universe levels.** The borrow checker and the prover infer them afterwards.
4. **A generic associated type is two hidden traits,** one for the type and one for its bounds. So most passes treat it as any other trait's associated type (`src/family.rt`).

## Limits of generic associated types

- An argument isn't checked to be well formed. Nor is it checked against its bounds, if a header names a known impl's type.
- A type that is endless only at one instance aborts at run time.
- A method's bound can't give a value to a type that its impl's bound leaves open.
- `tests/language/families/errors/unsupported.rt` has forms that are refused.

## Limits of associated types under a `for<..>`

Such a type names the lifetimes that it is taken at (`src/table/binder.rt`).

- A header can name one only in a bound, and there not in a function type, a `dyn` or a closure's parameters. `tests/errors/lifetimes/projections/misplaced_projection.rt` has the forms that are refused.
- A call through a `dyn for<..>` can't name a type that the `dyn` leaves open.
- In a body's own annotation, its lifetimes are inferred, so it can't name one that a function type or a `dyn` around it binds.
- An associated type in a header is refused if it has a lifetime of the impl that the header gives no value, or two. Under a `for<..>` condition, or for a generic associated type, it gets one only from a binding in the first bound in scope that meets the condition. A header may still name the type of an impl that doesn't apply at its lifetimes, such as one for `&'static u8`.
- Two bounds under a `for<..>` don't share the associated types of a supertrait.

## What is proved

- A type's children come before it in its table, also in a table that was read from disk (`specs/Table.antt`).
- `unify` keeps exactly the solutions in which its two types are equal, and fails only if there are none (`specs/Unify.antt`). That covers a table with no `Error`, which a body gets only after a mistake.
- Once items are checked to be closed, a handle on one follows each mention with no way to fail (`specs/Closure/Closed.antt`).
- Closing the items again tests only those that are new or have a future or a returned type, as long as traits and impls stay (`specs/Internal/Earlier.antt`).
- `Tested` checks an item when it is first mentioned: each mention has the arguments that are declared, and each witness shows the trait that is asked for (`specs/Checks/Kinds.antt`).
- Each item that `Tested` marks is well kinded, and leads only to marked items (`specs/Checks/Tested.antt`). It refuses none that is in a set of such items (`specs/Checks/Reachable.antt`).
- `proved::Inference` keeps each type in its table, and adds no id but those that it is given (`specs/Ranges.antt` and `specs/Known.antt`).
- An item decodes to what was encoded.

It isn't proved that `unify` returns, or that a solution remains when it succeeds. Tests cover the occurs check, on which both rest.
