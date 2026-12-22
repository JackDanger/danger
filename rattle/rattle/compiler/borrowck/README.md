# The borrow checker

It checks one typed body's moves, mutability, loans and lifetimes, and changes nothing. It isn't trusted: a mistake here costs a good program or a missing proof, never a false theorem. `specs/` has the rules, which the code isn't proved to follow, and `src/lib.rt` the interface.

## Big ideas

1. **A borrow may be returned on one path and end on another.** Each loan is first checked as if every flow held at every step, which is fast. Only a loan that fails is followed path by path.
2. **One walk checks moves, and another turns the body into steps, flows and loans.** The other analyses read only those.
3. **A type's lifetimes are a flat list,** so subtyping is a zip. Every bound comes with its witness, so there is no trait solving, and a witness that holds at any lifetimes is skipped. One for a `for<..>` is checked once, and renamed for each use (`src/witnesses/general.rt`). A part that repeats in a witness is read once for each list of origins that it is asked of, also where an item stores the witness (`src/witnesses/stored.rt`). A chain of calls reuses what the earlier calls' witnesses showed, and the body is walked again without that unless it passes at once (`src/witnesses/kept.rt`).
4. **Work is in proportion to the borrows.** The second walk ignores what can neither hold a loan nor be lent, liveness is computed only for what holds a loan, and the state for moves covers only what is in scope. Loans that flow to many origins share one search (`src/loans/wide.rt`), and a long search stops if its loan is alive at no step that conflicts with it (`src/loans/threats.rt`). A trait's lifetime bounds on its associated types are read when the body names one (`src/witnesses/promises.rt`).
5. **A closure is checked before the function that makes it,** and passes up what it needs of its own type's lifetimes. A bound that its maker can't name is replaced by a stronger one (`src/closures/stronger.rt`). What has to outlive a lifetime that it binds is asked to be `'static`, or to outlive a lifetime that its parameters imply lasts longer.
6. **A function that returns an `impl Trait` is usually walked once.** The walk that chooses the real type's lifetimes also does the check, if it can show that the choice would pass (`src/signature/returned.rt`). Where many lifetimes are to be chosen, their searches go by classes of equal origins (`src/regions/open.rt`).
7. **Nothing recurses.** Walks keep their stacks on the heap, and the functions that read types and witnesses are the steps of one machine (`src/regions/terms.rt`). The simple cases skip it, in loops of their own.

## Corner cases

It is strict about these:

- Equal parts of one witness share their lifetimes, if each would have over 2,048.
- A value that can't be dropped has to be moved, and a local that a borrow has pinned can't be, unless its type is `Unpin`.
- A `for<'a>` ranges only over the lifetimes at which its types are well formed. What they need to outlive `'a` is invariant, as `T` is in `fn(&T)` and `fn(&[T])`. In a field's type, so is every other argument of a struct that has `'a`.
- A function that becomes a pointer has to get each bound that its signature implies from the same place in the pointer's type, if the result rests on it.
- A value keeps its type's `for<..>`, and the order of the lifetimes there. So an `fn(&u8)` isn't an `fn(&'static u8)` or an `fn(A)`, and the same holds of a `dyn Fn`. A function's name or a closure coerces to any of them.
- A variable that is used later keeps all of its borrows alive, and one that is dropped later keeps those that its type's drop may use, even in a field that has been moved out.
- A function's name that becomes a `dyn` at once, as in `Box::new(f)`, is a pointer. So the `dyn` can't outlive a lifetime that the pointer doesn't bind, such as one that is only in its result. A closure that calls it avoids that.
- A two-phase borrow uses its variable again after the other arguments, so all of that variable's borrows last until then.
- Of a returned `impl Trait + 'a + 'b`, callers can use only the first lifetime, and its own function neither.
- A bound on an associated type brings its trait's lifetime bounds and its supertraits', but not those on that trait's own associated types if a binding fixes them.
- An associated type in a signature that is left as written, though an impl gives its value, is invariant in that value's lifetimes.
- A signature implies no bound on the other arguments of a returned `impl Trait + 'a`, as a caller may meet that by `'a`.
- A `&'a [I::Item]` parameter doesn't give `I::Item: 'a` to the impls of a returned `impl Trait`, nor does a `Vec<&'a I::Item>` field to a derive or a method. Write that bound on the function, on the struct for a derive, or on the method's impl.
- If a returned `impl Trait` could hide either of two unrelated lifetimes, it takes the first that is declared, unless it has its own `+ 'a`.
- An associated type that a returned `impl Trait` leaves open isn't known to be `'static`, even if its trait says so. If that is by `Any`, write `impl Trait<Item = impl Any>`.
- Under `T: Trait<A = <T as Trait>::B>`, `T: 'a` doesn't give `T::B: 'a`.
- Each use of an impl has to show that its header is well formed, which its methods then assume. An `async fn` has to show that of its own output.
- A `Kept<I::Item>`, for `struct Kept<T: 'static>`, doesn't imply `I::Item: 'static` from a header in a closure or an inherent impl, nor for a nested or generic associated type. A struct's `where I::Item: 'static` is never implied. So write that bound.
- A struct or an enum with a `&'a I::Item` or a `&'a mut I::Item` inside a `dyn`, a cell or a function pointer can't drop that field, and gets "a generic type may not live long enough" at its first word. Write `where I::Item: 'a` on it, and on a free function that takes it.
- An impl has to show the lifetime bounds of each trait that bounds one of its associated types, even if that trait's impl did.
- A derived impl, or that of a returned `impl Trait`, has to meet its supertraits and its trait's other bounds as a written one does.
- A closure that needs `I::Item` to outlive one of its lifetimes tries only one way: a lifetime that it knows to bound `I::Item`, or else `I`. It doesn't know what its function's signature implies of `I::Item`.
- A guard can't change or move its subject, or a pointer to it, even on its way out, as in `Some(_) if c || return o`.
- An arm that is never chosen has to move a value that can't be dropped, even if a guard above it always has. Remove the arm.
- A generic associated type's arguments imply no bounds, and only its first lifetime bound counts. A closure can't use its function's `where T::Item<'a>: 'b`.
- A trait's `for<'a> Self::Item<'a>: Bound` brings none of `Bound`'s lifetime bounds if `Item`'s arguments repeat a lifetime, or if another type there may narrow one, as `&'a Self` does (`src/families/openings.rt`).
- `type Item<'a>: Bound`, or a trait method's `-> impl Bound`, brings none of `Bound`'s lifetime bounds, since no impl shows them again. Write them too, as in `Any + 'static`.
- A trait's method that is `async` or returns `impl Trait` is refused if a parameter's type has a nested borrow of a type parameter or `Self`, as `Option<&K>` does, or implies a bound between two lifetimes of a struct. Name the lifetimes, and write `where K: 'a` or `where 'b: 'a`.
- A function's `where for<'a> T::Item<'a>: Bound` brings none either, and a lifetime bound that names what a `for<..>` binds, as in `for<'a> T::Item<'a>: 'a`, is asked and assumed only at `'static`. State each at the function's own lifetime.
- A function pointer or a `dyn Fn` can't assume a generic associated type's `where` clauses for a lifetime that it binds.
- A lifetime that a `for<..>` binds can't move under another binder, as it would in `for<'a> fn(T::Of<&'a u8>)` with `type Of<X> = fn(X)`.

And it is lenient about these:

- Nothing unwinds, so no value is dropped on the way out of a call.
- Types in unreachable code aren't checked, nor are the bounds of a function that is named but never called or coerced.
- In `<T as Trait>::name`, the lifetimes that `T` and `Trait` write are inferred afresh, as are those in the types of `value.method::<..>()`, and a method's own in a call through a `dyn`. A constant that is a number isn't checked at all.
- A type infers the `'static` bounds that its fields need, as it does their other bounds on lifetimes.
- A signature may name a generic associated type without its `where` clause, which each call then has to show.
- An impl may give `type A = Kept<T>` with no `T: 'static`, which each use of the impl then has to show.
- `for<'a> T::Item<'a>: Bound` doesn't force `T: 'static`, since it ranges only over the lifetimes that `Item` allows.
- A closure outlives whatever its captures do, even if its result doesn't. A function is first checked without this, since a proof needs the closure's other lifetimes and its function's bounds to last too. That stricter rule stays for an impl's header.
- An `async` block outlives whatever its captures do. If it captures another block, or a type that mentions a bound, it holds all of that one's generics or its function's.
- A returned `impl Trait + 'a` outlives whatever `'a` does, and keeps only `'a`'s loans alive, whatever its other arguments. So it may be returned in turn, even if a type argument borrows a local. This too is tried second (`src/regions/unheld.rt`).
- A closure captures only what it reaches through a reference.
- A guard may change a place that no later test or binding reads.
- A closure's inferred result may borrow from an annotated parameter, as in `|x: &u8| x`.

## Ids

Every id in `Facts` and `Tables` is proved to be in range, so their lookups can't panic. A function requires that of each id it takes, and ensures it of each that it gives, in the words of `specs/Ids/`. A loop that adds rows needs a one-line invariant in `proofs/`. If a goal stays open where branches join, split the function.

## Ill-formed input

It can't panic on a body that an earlier pass got wrong. Each entry requires or tests ranges (`body::Ranged`), and tests what else the proofs need: scopes and typing (`body::are_bodies`), and each item at its first mention (`types::Tested`). `specs/Internal/Known/` has the words for what was tested. No test substitutes types, so lists of regions are compared where they meet. A failure of either kind sets a flag that outlasts the check, and the entry gives `Error::IllFormed` (`specs/Faults.antt`). The driver prints that only if the crate has no other error.

## Testing

`tests/` has the hard cases, each file with the errors that the compiler has to print for it. `tests/faults` gives each entry ill-formed input.
