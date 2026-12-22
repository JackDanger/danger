# Derivations

A derivation lists the typing rules that prove a typed body. This crate chooses one from the borrow checker's answer, and `../proof-terms` turns it into goals and a proof. A function's theorem mentions neither, so nothing here is trusted.

## Big ideas

1. **Rules handle ownership, and authors handle values.** A derivation never mentions a value or a clause. It leaves named goals, which need separation logic only for a starred clause, such as `requires*`.
2. **A context is the borrow checker's state.** It says which places *may* be lent or moved. So branches join by a union, and lifetimes end in any order.
3. **A lent place's value is whatever its reference ends with.** When a `&mut` is discarded or its lifetime ends, its last value is its current one. So a returned `&mut` needs only a plain `ensures`. These facts work like observations of prophecies, but are built on ghost names.

## Goals

This is `../proof-terms/tests/examples/lists`, which also has its proof. The comments name all of its goals.

```rattle
pub enum List {
    Last(u8),
    Cons(u8, Box<List>),
}

#[total]
pub fn last_mut(mut list: &mut List) -> &mut u8
    ensures found { result.old ≡ specs.last list.old }
    ensures updates { list.new ≡ specs.set_last list.old result.new }
{
    loop {                                      // loop-list-init
        match list {
            List::Last(item) => return item,    // returns-in-Last-clause-found and -updates
            List::Cons(_, rest) => list = rest, // loop-list-preserved and -smaller
        }
    }
}
```

In `proofs/`, `Invariants.antt` gives what goals are stated with, such as each loop's invariant. The other files prove the goals, and no answer can change one. The compiler prints each open goal with what it knows, and then declarations to paste for the invariants and the first answer.

The invariants may import definitions and lemmas from any module below `proofs/Lib.antt`, as in `../proof-terms/tests/examples/scalars/imported`. That module, the files below it and all that those import can't use `goals`, `needs` or `invariants`. What goals are stated with is still declared in `Invariants.antt`, or in a file below it that it re-exports, as by `pub from Below use *`.

- A function may run forever unless it is `#[total]`. Then each loop but a `for` also needs a measure. In any other function `f`, only a loop under a lock with a level does, given apart as `f-loop-i-measure {𝓁} : f-loop-i-measure-given {𝓁}`.
- A `for` that is given no measure ends by how many items it has left, and still has the goal `loop-x-smaller`, which the default tactic answers. Unless it is over `a..b`, that count is its iterator's `remaining`: `loop-x-finite` asks that it start out finite, and each turn knows that as `loop-x.is-finite`. A function that has only such loops, and needs no invariant, is left out of `Invariants.antt`. Otherwise write its record in its own definition, without `loop-x-measure`. See `../proof-terms/tests/examples/recursion/for_loops`.
- A total recursive function needs `f-size`, which mustn't depend on a `&mut`'s last value. If computing doesn't show that, as for a generic recursive type, `Invariants.antt` says so once for the type, as `X-size-settled {𝓁} : X-size-settled-goal {𝓁} size`. The logic's `by_induction` leaves a case for each variant. A function uses the lemma of its first parameter that has one, unless it has its own `f-size-settled`, and a loop's `-settled` can cite it. See `../proof-terms/tests/examples/recursion/forests`.
- `f-size` is an `abbrev pub` in `Invariants.antt`. It takes the generics and the arguments as a clause sees them, so for `fn f(n: &u8)` it is a `RefValue ℕ → ℕ`. `given.f-size-type {𝓁}` is that type, and it takes `f`'s further levels too. Calling a method directly doesn't count as calling its impl's others.
- A recursion through a closure needs a size for that closure too. There its value has the type `crate.closures.f-closure-1-Value`, applied to its captures' types.
- An integer operator or an `as` has a goal, such as `overflow_add-sum`, `nonzero_div-q` or `cast-small`, named after the variable that gets its value. Arithmetic on floats has one like `not_nan_add-x`, and an index has `in_bounds-a`.
- A checked operator, as in the dialect, has no such goal. Its statements are one step, which is named as a call of its method would be, such as `add-sum`.
- An unsigned division by a nonzero literal has no goal, nor does a literal shift by less than a fixed width, or a literal index below an array's literal length. So an array's pattern has none, but for `as_array-rest-allowed` where a function that mustn't panic binds `rest @ ..`. A signed division always has `overflow_div`.
- A slice's pattern has none either, nor has a literal index below a length that one has tested, until the slice changes.
- A `Hasher` that leaves `state` at its default needs no answer for its methods' `ensures`.
- A call's `requires` is a goal, unless it asks only for the preconditions of closures that have none, or that are `Unconditional`. Such a clause is like `F-FnOnce.pre work tt`, or is made of those by `×` and `(it : T) →`.
- A clause that is `⊤` or `Unit` leaves no goal, nor does anything after one that is `⊥`, or a call's limit that is `no_effects`. Nor does a method's `ensures`, if each clause applies a member whose default of `λ _ _. ⊤` the impl keeps. These forms are read from AnTT's parse, so layout, comments, parentheses and the names of binders don't matter. No definition is unfolded.
- A type's invariant is asked for as late as possible, as `invariant_of-x`: just before a changed value is used whole. If the value is borrowed, it is also asked before its reference is discarded, and before an `await`. So a loop that changes a struct's field keeps only what its own invariant says. An enum's is asked before a join or a loop's head that it differs at. So is any, if another way in has lent the whole value to the caller by `&mut`. A reference stays past its scope while such a field is lent from it, as after `let Pair { low, high } = &mut self.pair;`.
- In an array or a slice, it is asked of each element that was written, unless a later write had the same index. It is also asked at the end of a branch or a loop's turn that changed any element, and before such a loop. Indexing a `Vec` uses it whole. Each statement has to keep an invariant that is behind a reference in an element, or in or under an enum, a recursive struct or a type with a model.
- A loop's invariant sees `this-call`, `args` and each variable in scope that isn't moved. That includes one past its last use, unless a branch or a loop changed it and nothing used it after that. One that is shadowed is `x-2`. For one that the loop changes, `x-initial` is its value on entry. A struct that is open there also has `fields_of-x`, and `fields_of-x-initial` if the loop changes it. In `for x in items`, the iterator is `x-iterator`, after the loop's label if it has one. In `for x in a..b`, the counter is `x` and the end is `x-end`. With no name, they are `for-counter` and `for-end`. The measure sees the current value of each that is still used and isn't lent or pinned, and `fields_of-x` for the structs that are open in it. If one may hold a `&mut`, as another crate's struct with a lifetime and private fields may, `loop-i-settled` asks that the measure not depend on that reference's last value. A `dyn`, a `&'static mut` in a field or any other private field gives that goal too, with `refl` as its default answer. That is also the default where only a variable whose invariant may be broken gives it.
- That is false of a measure of a generic value, since an impl's ghost member may read a last value. Give a bound instead, as `f-loop-i-bound {𝓁} : f-loop-i-bound-given {𝓁}`, which may depend on `f`'s generics and ghosts but on no variable. Then `loop-i-bounded` asks that the measure start within it; see `../proof-terms/tests/examples/recursion/bounded`. A recursion's size has no such bound yet.
- `f-given` has a call's ghosts, as `CALL-ghosts`, which sees only the arguments whose types have no lifetime or parameter. Given apart, as `f-CALL-ghosts {𝓁} : f-CALL-ghosts-given {𝓁}`, it sees them all, so it can make such a bound the measure itself. Then `CALL-ghosts-settled` asks that it read no last value, with `refl` as its default answer.
- In a function with `io` clauses, an invariant and a `prove!` see the log as `io.old` and `io.now`. So a `prove!` between two calls names a fact that every later goal has. One in an `#[unconfined]` function can't use them, since its plain contract has no log.
- `loop-i-smaller`, `loop-i-finite` and `loop-i-bounded` may assume the function's `total_if`, unless it takes locks.

## Answers

No tactic runs unless `proofs/` asks for one. The first of these that applies answers the goal `GOAL` of a function `f`.

| Where | What you write | What it answers |
|---|---|---|
| One public module of `proofs/` but the invariants, or any file if `Lib.antt` exports the name | `pub f-by_hand : goals.f`, in [the setting of a proof by hand](../../../docs/BY_HAND.md#the-goal) | All of `f`'s contract, in place of the generated proof |
| The same | `pub f {𝓁} : f-needs {𝓁}` | All of `f`'s goals |
| Any public module of `proofs/` but the invariants | `pub f-GOAL {𝓁} : f-GOAL-goal {𝓁}` | That goal |
| `Lib.antt` | `pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic` | Each goal that it can |

`f-needs` and `f-GOAL-goal` are in `Rattle.CRATE.crate.needs`, `f-given` is in `Rattle.CRATE.crate.given`, and `goals` is `Rattle.CRATE.crate.goals`.

Whatever cites a goal or a `-given` binds the logic's level like that. If `f` has a loop invariant, a `prove!` claim or a clause that stands for a starred one, `f-given` also takes a level for those, which AnTT infers from `f-given {𝓁, _}`. If `f` is generic, each `-given` also takes its generics, as in `f {𝓁} : (g : _) → f-given {𝓁, _} g`, and then its ghosts if it has any.

An answer is found by the name that it is declared with, so don't give a public lemma a function's name. The function `m::f` is `m-f`, except that `m::uses` is `m-uses-item-1`, since a function `m` would have an `m-uses`. If a module has a type or a trait `f` too, the second of them is `m-item-2-f`, and a macro's items come after the written ones. In an `extern` block it is `extern-f-2`. If two items would still share a name, as a total recursive `m` and `m::size` do, the compiler asks you to rename one.

`default_tactic` is a `ruleset`. The tactic calls `grind_qf`, and then `grind` with that set. It has a type's `agrees` only if the goal mentions that, or a file of `proofs/` other than `Impls` names its `T-agrees-Hidden`. If it leaves a true goal, answer that one in `proofs/` with the set or the facts that it needs, as in `f-goal known = grind elements`, with that set from `native.List`, or `grind only (auto, known.requires)`. `auto` has lemmas on signed integers, lengths and the bounds of `&`, `|` and `^`, and `pub ruleset default_tactic = (auto, my_lemma)` adds one. `with_powers`, beside `auto`, adds those on powers of two, which `1 << bits` needs. `m-default_tactic` covers only the functions whose names start with `m`, such as a module's, and the longest match wins. A tactic doesn't find a loop's invariant, unfold an `unfoldable` spec or prove an impl's law. For such a spec, add a lemma with its equation to the set, or write an answer with the line `unfolding NAME`. One `grind_qf` can answer all of `f-needs`. A tactic does see through an `abbrev`. `tests/prover/tactics` has examples. A `#[tactic]` attribute in the source is an error.

## What a goal knows

A goal takes a record with an entry for each step on the way to it. For a function `f`, that record's type is `needs.f-at-GOAL`, as in `needs.solve-at-write_number-requires`. Use that name in a lemma, since the numbered one that a hole prints can change.

| Step | Its name | Its fields |
|---|---|---|
| The start | `args`, `requires`, and `target` if the function uses a word | Each argument or clause |
| A call | The callee, then the variable that gets the result: `lock-head` | `result`, `ensures` |
| An operator | The variable that it sets: `sum` | `result`, `is` |
| An index | `element-a` | `value`, `is` |
| A `&mut` borrow | `borrow-p`, and later the equation `end-p` for its last value | `new`, and a slice's `length` |
| A test | `if-done`, `loop-i-test` | `is` |
| An arm | `in-Some` | The variant's fields, `is` |
| A `?`, even on an `Option` | `in_ok-x` or `in_err-x`, after its operand or the variable that gets its value | The same |
| A branch, once its arms join | `if-done` | Each changed place, `io` if an arm does any, `branch` |
| An enum's cast that reads its tag | `match-suit` | `value`, `range`, `branch` |
| A loop | Just its label, as in `scan`, but `loop-given` for `'given`. Or `loop-i`, after its `for` pattern, the first variable that its first exit tests, or else the first that it uses | Each changed place, `io` if it does any, `invariant` |
| An earlier goal | `at-`, then its name. Goals with no step between them share the first one's | That goal's record |

A test's name has a constant's value, as in `if-offset-lt1024`. A call takes its variable's name from a `let`, but not from an `if let`. A call's borrows are named after it, and its receiver's comes last, so in `a.append(&mut b)` that is `borrow-append-2`.

A call's `ensures` has a field for each clause. A first clause with no name is `value`, even if it is alone, so a clause that is added later renames nothing. Its goal is `returns`, and another's is `returns-clause-NAME`. With clauses about IO, these are in `ensures.plain`, beside `ensures.io`, and after an `await` they are in `ensures.lower`. But `requires` is just the clause, if that is alone and has no name.

A value comes with its type's facts: each number's range, array's length and invariant, and `⊥` for a `!` or an empty enum. They are in `ranges` for the arguments, in a call's or an operator's own `range` fields, and otherwise in an entry that begins with `ranges-`. A const parameter's range is `ranges.generics-N`, which is its type's for a `u8`, a `u16`, a `u32` or a `bool`, and otherwise a `usize`'s. A `bool` one is 0 or 1. A slice has `x-length`, that its length is a `usize`, and a `&mut [T]` has `x-last_length`, that it ends as long as it is. A slice or an array has each fact of its elements, as `x-items` or `x-items-FIELD`, for every `item` with `get_elem? x index ≡ some item`. A `Vec`, a `&str`, a `String`, or any other type that states its facts, has `x-facts` (`../statements/README.md`). A drop flag that differs at a join is `x-is_full`.

A printed goal only names such a fact if one of that name is above it, and shows just the first variant of an enum's `x-variants`. Each way of a `branch` comes under the pattern that `elim` needs for it.

A struct that has a model or is recursive is opened by the first use of a field. That gives its fields as `fields_of-x`, and the facts of all of them as `ranges-fields_of-x`.

One with a model is opened before a branch or a loop that uses its fields, and stays open. So the join names just the fields that changed, such as `x-count`, and goals see the model of those. If it is recursive, a change to any field counts as a change to all of it. Where all of it changes and an invariant in it may be broken, the join or the loop names every field too, and `x-is_built` says that those make `x`.

A function with a word over 32 bits in it, or an atomic intrinsic on 64 bits, is proved only for 64-bit targets, and so its crate's theorem holds only there. `core` is such a crate, so the same goes for every program that uses it. Just that function's goals have this, as `wide_words`, with `pointer_size` and `address_space`, so a caller of `AtomicU64`'s methods doesn't. In a crate that lists its `targets`, every function's do.

A constant or a static has no entry, and goals see its `NAME-value`, which computes. The invariants of the values in a static or a computed constant are one goal for the crate, `NAME-invariants {𝓁} : NAME-invariants-goal {𝓁}`, where a constant's `NAME` ends in `-constant-value`. It is reported at the static. It has a product for each type and variant, of a claim for each distinct value, and a tactic gets one claim at a time. Each function that borrows the static has the goal `invariants_of-NAME`, which that answers. A promoted value, or one with a function pointer, another crate's private field or a type with levels, has a goal for each value instead, such as `invariant_of-Digit`. None of these takes a record.

In a `drop`, `args.self` is the value, and the body's `self` is a borrow of it, `borrow-self`. The steps after the body call it `value`, as in `end-value` and `drop-value-item`.

Goals see a `u32`'s `x << k` as `x * 2 ^ k % 2 ^ 32`, `x >> k` as `x / 2 ^ k`, and `!x` as `2 ^ 32 - 1 - x`. A `usize` has `address_space target` for `2 ^ 32`.

A `&mut` in an enum that an arm leaves partly lent or moved ends before the arms join, so its `end-` entry is in `branch`.

The entry of `for i in a..b` has `is-between`, that `a ≤ i × (a < i → i ≤ b)`. From an unsigned `0` that is just `i ≤ b`, and a 128-bit counter has none. The next turn's counter is stated with a wrapping sum.

A test's `is` has no `!` in front, so `if !(a < b)` gives `b ≤ a`, and `if !done` gives `done ≡ false`. An arm that takes several variants, such as `_`, has a sum with a case for each. If the variant is known already, its arm names no new fields, and another variant's arm has `⊥`, as `never-in-None`.

An enum's cast reads its tag if the discriminants are consecutive. `value` is then the variant's position, and goals see the discriminant as that plus the first. `branch` is the sum that a `match` would leave.

An element has at most one goal and one entry, which serve each later use while goals see the same list and the same index. So a `match` adds none for a second test or a binding. An array's goal also outlasts a write.

An enum with a model that is tested more than once, as by a `match` with a guard and a `_`, first gets an entry `variant_of-x`. That has its variant's `position`, and each field that the function uses, such as `Exact-field-0`. Until it changes, each arm then says what those are, as in `position-is`. After the first test, a default with more than two variants left says only which positions it isn't.

The entry of an element that a slice's pattern uses in place also has `starts`, such as `a ≡ value ∷ drop 1 a`. It calls `core::slice::patterns` to bind `..` or to lend several parts. A join has `least_length` if every way in has tested the length.

From the first write under an element's invariant, `invariants_in-a` says that every element had it. One that is reached after that has `invariant_of-a`, provided that its index differs from those written.

In a value with many parts, what `end-p` says of a type that several fields have is the function's `ended-N`, an abbreviation.

When an array's `&mut`s end, `end-a` is an `ItemsEnded`. That computes if the elements are listed, and otherwise `item_ended`, in the checker's `Goals/EachItem`, gives one of them.

A join or a loop that only writes through a `&mut` names what it points to, so its last value stays the same. For a `&mut [T]` that is the list of elements, with `x-keeps_length`. A statement that is proved by hand counts as changing all of each variable that it writes to.

A return and a drop always add their arm, as in `returns-in-None`. Where another name repeats, the first keeps it, and the others add their arm and then a count. So editing other statements renames a goal only if it changes the goal's arm or its loop's first exit, or adds or removes an earlier step of the same name. Writing `i < n` as `n > i` does rename `loop-i`. A constant goes by its value, so changing `LIMIT` in `y > LIMIT` renames `if-y-gt100`.

## A closure's inferred contract

A closure with no clauses requires what its body needs of its captures and arguments, and ensures what its body does. One with no `ensures` still gets the second half. `../proof-terms/tests/examples/closures/inferred` has examples.

```rattle
fn xor(left: [u8; 4], right: [u8; 4]) -> [u8; 4] {
    from_fn(|i| left[i] ^ right[i]) // from_fn-requires-in_bounds-value-left and -right
}
```

- Its `pre` has a field for each of its goals, under that goal's name. A call of it has the goal `CALL-requires-GOAL` for each. So does a call that passes it, if the callee's clause is some binders and then its `pre`, and there the field is lifted, so an answer ends in `record { lower = λ known. .. }`. Any other clause is one goal, as is one about a reference to the closure.
- Its `total_if` isn't inferred, and its `pre` has to hold at every `this-call`. So if it has to end, and calls a function whose `total_if` reads `this-call.lock_limit`, write that clause on the closure too. It then needs its own `requires`.
- Its `post` has a case for each return, with what is known there and `self-returns`, the result's value. So an `FnMut` keeps each capture that it only reads.
- A goal stays in the closure if it or its record mentions something from `Invariants.antt`, a static, a string literal, or a decoder of a generic type. A `post` writes out the bytes of the first 32 strings. It leaves the other such facts out, and the printed contract names those.
- The closure has its own `target`. So for a `usize` not to overflow, what bounds it has to be a capture, an argument or a small number.

Write `requires { ⊤ }` to keep every goal inside, or `ensures { ⊤ }` to infer nothing. Less is inferred in these cases:

| The closure | What is inferred |
|---|---|
| Is passed as `Unconditional`, or has a `prove!`, a `total_if` or a `panics_only_if` | Only its `post` |
| Is returned in an `impl Trait`, becomes a pointer or a `dyn`, or is in a constant or a static | Nothing |
| Releases a lock, has a part that is proved by hand, or uses an opaque type that its header lacks | Nothing |
| Is at another level than the logic's | Nothing |

A closure that becomes a `dyn` doesn't know its function's `requires`. To give it a fact about a closure that it captures, wrap that one in a `#[keyed_by(Fn)]` struct, with the fact as [a ghost field](../statements/README.md#invariants).

Panics aren't inferred. Under `#![never_panics]`, a closure in a generic function may panic if a method of that function's bounds may, even one that it doesn't use. To rule that out, write `|| panics_only_if { ⊥ } { .. }`. Its `pre` is then no longer inferred, so write any `requires` that it needs.

## Macros

A step inside a macro's call, arguments included, begins with that macro, as in `check!overflow_add-sum`. It also adds its arm if that is inside a call. So adding a call, or editing a macro, renames no goal outside the calls, unless the macro writes one of these:

- A loop's first exit, or its condition.
- A value that another step is named after, as in `match next!() { .. }`.
- A closure, which is counted with its function's others.
- Members of an impl that has the same header as another. It is then counted last, and so is an impl that calls a macro whose rules only have the name of one that writes items.

A variable or a label that a macro names gets a `!`, as in `total!`, and a second one in scope is `total!2`. So `total` always means the caller's variable, and an invariant or a `prove!` can speak of both. A clause that the macro's rule writes sees a parameter that the macro names by its plain name, and a proof sees it as `args.count!`.

A call that writes items may start with `#[partial]`, if it has no `fn`, and its macro may put that on any function that it writes itself, unless another macro wrote it. Nothing else in a call's arguments is a contract, and one that the macro discards is never checked. [`docs/MACROS.md`](../../../docs/MACROS.md) says which clauses and marks a macro's own rules may write.

## When you prove by hand

| Case | What you write for `f` |
|---|---|
| You want to prove a block `'label` | `f-label {𝓁} : f-label-given {𝓁, _}` in `Invariants.antt`, and a proof `f-label` of `f-label-goal` |
| A statement has no rule | The same, under a name that the compiler prints with the reason |
| One of `f`'s clauses is starred, or a callee has a `requires*` | Plain clauses to stand for it, and a proof in the separation logic, as in `../proof-terms/tests/examples/resources/starred` |
| You want a callee's `ensures*`, which any other call forgets | The same. Giving `f-CALL*-rest` asks for it, or `f-CALL*-ensures` inside a branch or a loop. |
| `../proof-terms/README.md` lists it as unsupported, or AnTT rejects a generated proof, which is a bug in the compiler | The whole function's proof, as `f-by_hand` |

Code that is proved by hand can't return, await or leave an outer block, and its variables can't be lent or partly moved when it starts or ends. The compiler widens a statement with no rule to straight-line code that qualifies. If that would take in a branch or a variable on the stack, you label a block, which is never widened.

These statements have no rule:

- One that follows a raw pointer, makes one from anything but all of what a `&` variable points to, or enters a type that defines its own ownership. Such a function usually needs a whole proof. So does that type's derived `Drop` if a field needs dropping, since only its `impl Owns` says whether it owns its fields. `library/core/proofs/Unsafe/Memory/Cell.antt` has one.
- A drop or a match of an enum, or a replacement behind a reference, while something behind one of the value's `&mut`s is still lent. If a pattern such as `Ok(List(items))` goes behind a `&mut`, bind that first and match it on its own.
- Overwriting an element while something behind a `&mut` in any of them is lent.
- Pinning a variable that is lent or partly moved, or moving or changing all of a pinned one by other than `&pin mut`.
- Returning a loan on only one path, where its lifetime is invariant, is inside a `dyn` or a function pointer, or is in a variable that is partly lent or moved.

Everything else that passes the borrow check has a derivation, found with no search. That is tested, and not proved. A starred postcondition can't mention the result's bytes.

The crate doesn't panic. It first tests that the body's handles, names and items are there (`src/lookups.rt` finds each item once), and an ill-formed body is reported as a bug in the compiler.

A false goal usually means that the code is wrong, or that an invariant or a contract says too little. We know of these other causes:

- A callee's contract gives a `&mut`'s last value only in a starred clause.
- A `&mut` ends inside a value that doesn't show it: a recursive type, another crate's struct with private fields, or a model that forgets it.
- A `&mut` ends inside an array while something in or behind any of its elements is still lent.
- A write replaces a value that holds a `&mut`, and is partly lent, in an element, or behind a `&pin mut`. Use `take` or `replace`.
- A `&mut` ends inside a `pin self` that the body never uses, or in a derived `Drop` that doesn't show it.
- A `&mut` ends inside an enum that is still lent, and was used again or went around a loop after the `match` that lent it.
- An element's invariant is asked before it is mended, at one of the points under "Goals". Borrow the element once instead, as in `let item = &mut all[i]`.
- A field is still lent when its invariant is asked, because the reference that lent it is overwritten, is on the stack and leaves its scope, is beside another reference whose loan has to end, or exists on only some ways into a join or a loop. Choose between references to the whole values, and then borrow the field.
- One way into a join changes a struct's field, and another lends the whole struct by a `&mut` that ends after the join. Its invariant is then asked of the value that comes back.
- A `drop`'s body breaks its type's invariant. Its `self` is a `&mut`, so that is asked again before the fields are dropped. A `&mut` among them ends inside the whole value.
- A struct's fields have only what its model says after a join, if one way changes it whole, or if it can't be opened before the branch. That is when it is lent, in an element or an untested enum, or behind a `&` that isn't a variable of its own. A loop's measure sees only the model, and two references to one struct open it separately.
- A field has its facts only once it is read, if it is an enum's, or if its struct is opened while lent, in a partly moved local, or inside an enum that is in a local or behind a `&`.
- An enum whose model merges variants or forgets a field is tested again as a copy, or through another reference. Only the model relates the two.
- A `match` leaves out a variant that has an empty field, and either leaves out another too or is on a field of a local.
- The last value of a `&mut` that reaches the caller has none of its type's facts, such as a range or an invariant. A slice's length is an exception. So is the invariant of a field that is lent whole from a struct, if its type is a struct of the same crate: the goal `invariant_of-x` before the reference is discarded has it, as `returns-x-field`, and no later goal does. Otherwise make the fact a premise of the clause or the invariant, as in `result.new < 256 → ..`, since whoever gets the value back has it.
- A slice's length is known to fit an `isize` only if its elements are integers, `bool`s or `char`s, unless `Invariants.antt` gives `NAME-short_slices` (`../proof-terms/README.md`).
- The argument needs ghost state, such as for what other threads did.
