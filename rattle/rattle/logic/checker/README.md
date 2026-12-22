# The checker

A generated proof gives this checker a derivation, as data. The checker tests that each rule applies, and reads off the goals that are left for the author. It is proved once, from the lemmas in `../typing`. So a function's theorem is an ordinary triple that doesn't mention it, and each rule can still be used by hand.

## Big ideas

1. **The state is the lemmas' own.** A variable's loans are the tree that the typing rules use, and the checker runs their conditions on it. Nothing is symbolic. The variables are in a tree (`Rules/Keyed`), so a step's cost hardly grows with their number.
2. **A type is a number.** Each function has a table of its types, whose lifetimes go by position. The proof gives each a `Name` and a few laws, so a user's type needs nothing of the checker.
3. **The steps give the code.** `Lowering` turns them into MIR, which has to compute to the function's own. The checker never parses MIR.
4. **Values are apart from ownership.** `Checking` never sees a model, and `Goals` never sees a loan. Goals are cut at labels, so that each is small.

## Drop flags

Where paths that differ in a drop flag join, the variable gets a *tie*: what may be moved or broken if that flag is set, and which other flags are then clear. Testing the flag narrows the loans to that. A step keeps each tie outside its own footprint (`Rules/Damage`), so flags are never combined.

A step that changes the lifetimes in a variable's type may first take the ties apart, into cases that last until the next join (`Rules/Cases`). That doubles with each flag only if a part with that lifetime may be moved, and may also be lent or partly moved.

## Proofs by hand

A `by_hand` step hands some whole variables to the author, who proves one statement in the separation logic and gives them back. The rest of the function sees it as a call, with plain clauses that the author chooses. The statement has to end normally, so it can't `return` or leave an outer block.

A variable may be a ghost, which has no local and owns any formula. A function's starred precondition starts as one, and its starred postcondition has to be one at a `return`. A `by_hand` step with no statement exchanges them. A plain call's callee may have an `ensures*`, which is forgotten.

## Lent fields

A `seal_invariant` step restores an invariant from those of the fields that are lent, at their last values. It lends the whole place for good, so only the step's own goal may assume them (`../typing/src/Rules/Sealing.antt`).

## Elements

A path goes through an element as it does through a field, and all of an array's elements have the same loans. So an invariant that is broken in one may be broken in any, and its goal is about all of them (`Rules/Elementwise`). A generated proof reduces that to the ones that were written (`Goals/EachItem`). An element that can only be read gets a `&` instead, by `reach_element`.

A pattern lends several elements at once by calls that split the slice. `Goals/Splits` shows that each keeps its model, so a variant that was tested before needs no second test.

## Locks and handles

A function that leaves its thread's account alone at every call has an ordinary certificate. It shows this of each callee whose spec binds the account, as for a lock with no level. In any other, the account is a ghost variable, so joins and loops bind it like any value. Only a `call_with`, `drop_with` or `replace_with` step changes it, and the goal at a `return` is that it is what the contract says. Any other call or drop either shows that nothing is owed, or has to end if something is, below every lock that is held. A callee that changes the account goes by its total triple in debt too, or by its partial one if that serves in debt and the function isn't total. Likewise a loop's measure has to fall on each turn that ends in debt. `Function/Locking` has the certificate. It also serves a function whose own spec binds the account. Neither the function nor a callee that changes the account can have starred clauses. In debt, a callee gets none of the function's own bounds, so a generic function can't pass a guard on with one. If the callee changes the account, its `lock_limit` is no higher than the function's.

## Async functions

An `async fn` has one derivation, from top to bottom, and four certificates in `Async/Function`. A variable in the frame is a *resident*. Only the whole function knows that it has a frame, so each step that needs one is also an exit, `asks`, which a plain function refuses. `find_again` gives a resident's local the address that it has already, so that a backend can omit those that a resume makes.

The exits at the `await`s have the checker's state there. `Async/States` turns those into what the future owns, and `Proofs/Async/Resuming` shows that the rest of the derivation also serves a poll that starts at the label.

A `poll` that takes locks has the account as a ghost variable too (`Async/Locking`). An `await` asks that nothing be owed, sets the variable aside, and gives it back afterward, so the future never holds it.

A future's name carries that of each type in its body. If those include its own, it carries only its generics, from which its definition works out the rest (`Async/Recursion`).

## IO

In a function with clauses about IO, the system calls so far are a ghost variable in the same way. So its goals are plain, and a loop's invariant may speak of them. `Function/Io` has the certificate.

## Opening a `dyn`

The body of a `with_witness` is checked against tables of its own, which add the hidden type, its callees and its locals. Its laws are proved for every type that the `dyn` may hide. The state goes in and out as at a block, loans and all, since a variable's holding depends only on its type (`Proofs/Steps/Dyns/Reseating`). So do ghosts, such as the account or the system calls so far, and the body's calls have the same kind of laws as its function's. `Generics/Openings` has the certificate.

The hidden type's methods hold while the `dyn`'s lifetime lasts. If that has a loan's key, the body's scene fixes the key's atom, so a callee can name it. The body may end such a key, but can't begin it again.

## Statics

A borrow of a static that nothing writes, such as a string's, is a call with no arguments. The proof gives a reader, which follows the static's type, and the checker reads the value from the static's MIR. So the proof doesn't grow with an array, though it has a reader for each path to another static. The reader of a type with an invariant takes only the values that it lists, and the call requires that those meet it. `Proofs/Steps/Statics` has the rules, and `Goals/Constants` the readers.

A static that holds a cell needs no reader, since its first borrow shares it as its own type (`../typing/src/Cells.antt`).

## Addresses

A cast of a raw pointer is a call too, whose code is the operator's. So is making one from a `&` in a local, which gives a pointer that owns nothing. `Proofs/Steps/Addresses` has the rules.

## Two results

Arithmetic such as `overflowing_mul` is one `operate_wide` step, which makes a tuple and has no goal. `../typing/src/Scalars.antt` says what its fields are.

## Checked operators

A `fail_if` step is a branch to a call that doesn't return, so it needs no label. A checked operator is ordinary operators with one or two of those. `Goals/Checks` turns each test into the panic's cause, or into the plain operator's condition and that the result didn't wrap.

## Boxes

Calling a `Box<dyn FnOnce>` is one `call` step, which also frees the box. The library shows how its boxes are freed and what that does, as a `Boxes`, and `Proofs/Steps/Dyns/Boxes` has the rule.

## Pins and receivers

A pinned variable has a type number of its own, which has no places. So no step can move it, and it has to be dropped before its scope ends. A function goes behind a `&pin mut` to an `Unpin` type by turning it into a `&mut`. It can reborrow any `&pin mut`, which lends the whole place that holds it. A receiver that is passed in place is variable 0, in memory. `tests/src/Pins.antt` has the refusals.

A pinned struct or enum that isn't `Unpin` is held as its fields, if it is a variable or the referent of a `&pin mut` in a local. A path goes on from an ordinary field as usual, and ends at a `pin` field, which can only be lent, replaced or dropped in place (`Places/Pinned`). A future keeps it in the same form (`Async/Pins`).

## Reading order

The examples are Rattle source, in `compiler/proving/proof-terms/tests/examples`. The tests here show what is refused, and `tests/src/Accounts` has a few certificates written by hand.

| | |
|---|---|
| `Tables`, `Steps` | What a generated proof writes. |
| `Goals` | What it then has to prove. |
| `Places`, `Rules`, `Rules/StepRules`, `Rules/Joins`, `Checking` | The checker. A refusal gives the step's number. |
| `Meaning` | The laws for types and callees. |
| `Generics/Evidence` | How a call meets its callee's bounds. |
| `Invariant`, `Proofs/Soundness` | The theorem. |

A new step needs a clause in `Lowering`, `Rules/StepRules` and `Goals`, and an `IsSound` in `Proofs/Steps`.
