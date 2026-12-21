# The front end's reference

This is a second front end, which translates source to MIR. It doesn't define the language. It has to accept the compiler, for the bootstrap, and follows the rest of the language as a best effort. It's written in AnTT to be read, and prefers a plain rule to a fast one. Its MIR should behave like the compiler's, but isn't the same text.

`RULES.md` gives some of its rules in prose.

## Reading it

A function takes four forms: syntax, a typed tree, a typed body (statements with explicit drops, imported as `Code`), and MIR. The first and last steps are outside this folder, so it also rests on about 2,700 lines of `compiler/syntax/specs` and 1,500 of `compiler/body/specs`.

Read `src/Types.antt` first, and then `Program/Crates`, the entry point. The rules are in `Names`, `Traits`, `Typing` and `Elaboration`:

| Question | File | Definition |
|---|---|---|
| What does a path mean? | `Names/Scopes` | `resolve_rest` |
| Which name wins under globs? | `Names/Scopes` | `seen_in` |
| How are imports resolved? | `Names/Imports` | `repeat_rounds` |
| What is a thread local's stage? | `Names/Externs` | `stage_of` |
| What does a macro write? | `Macros/Expansion` | `output_of` |
| Which borrows last for ever? | `Typing/Promotion` | `is_promoted` |
| Which impls may meet a bound? | `Traits/Candidates` | `candidates` |
| Which of them does? | `Traits/Solving` | `choose` |
| In what order are types inferred? | `Typing/Bodies` | `infer` |
| Which method is called? | `Typing/Members` | `method_of` |
| Which coercion applies? | `Typing/Coercions` | `coerce` |
| How is an expression evaluated? | `Elaboration/Expressions` | `place_expression`, `value_expression` |
| When is a temporary dropped? | `Elaboration/Temporaries` | `temporary` |
| In what order are variables dropped? | `Elaboration/Jumps` | `drop_scope` |
| What is dropped after a partial move? | `Elaboration/Drops` | `pieces` |
| What does a closure capture? | `Elaboration/Captures` | `captures`, `kind_of_closure` |

Leave two folders for last. `Checks` only refuses programs, and `Encoding` writes types, tables and constants in MIR's form.

### AnTT for a Rattle programmer

| AnTT | Rattle |
|---|---|
| `abbrev pub f : A → B`, then `f a = e` | `pub fn f(a: A) -> B { e }`. Several clauses are a `match`. |
| `λ x. e` | A closure |
| `elim x [ p ↦ e ]` | `match x { p => e }` |
| `elim [ p ↦ e ]` | A closure that matches on its argument |
| `Action S A` | `fn(&mut S) -> Result<A, Failure>`. A `Result A` has no state, and `pure` is `Ok`. |
| `x ← e` and `f (← e)`, in a `do` | `let x = e?;` and `f(e?)` |
| `◌++◌` | An operator's name, with `◌` for each operand |
| `record x { a = e }` | `S { a: e, ..x }` |
| `mod M (a : A) where` | Each definition in it takes `a` first. `from M a use f` passes that once. |
| `⦃x : A⦄` | A parameter that is passed implicitly |

## What it doesn't check

It accepts some programs that the compiler refuses, and what it says of those means nothing. For example, a value that is moved twice is dropped twice. It doesn't check:

- Contracts, levels, lifetimes, borrows, moves or mutability
- That a linear value is used up and never assigned over
- That a value with a written `Drop` is only taken apart as `RULES.md` allows
- `unsafe` or pinning
- Which of core's functions a constant may call
- That each `extern "Rattle"` function has a definition
- How many traits a `dyn` lists
- Which orderings an atomic operation may be given
- That a glob doesn't hide the prelude's or an outer scope's name from a macro call
- Empty ranges such as `5..=1`, and unused parameters as in `struct S<T>;`

## Known faults

The reference translates these wrongly:

- `Any` works only for a type with no arguments, `type_name` is empty, and `needs_drop` is always true.
- Outside the library, the compiler adds `Clone` to a bound `T: Copy`, and so runs a written `clone`. The reference copies the value.
- In the Rust dialect, an operator that overflows is undefined, where it should panic.
- In a macro, `format!("{x}")` reads the caller's `x` if both have one, and a variable with a capital isn't kept apart from the caller's.
- A call that comes before a `macro_rules` of the same name in its module takes that one.
- `&str` is the built-in type even where a struct or a parameter is named `str`.
- In `let [_, rest @ ..] = &array`, `rest` is a slice and not an array.
- In stage 0 every `Send` or `Sync` bound holds, which can change the method that a call picks.
- A derive doesn't bound a field's associated type, such as `T::Item`.
- In the dialect, a `dyn Fn` lacks `Unconditional`, and a struct that has `I: Iterator` also needs `I::Item: Drop`.
- Three calls in `../tests/language/macros/rules` take another rule: two of `takes_block!`, and `is_dollar_crate!`.
- In the dialect, comparisons and hashing are still the traits with laws, and not the loose ones. So stage 0 refuses code that needs the loose ones.
- In a constant, a closure with no captures that is borrowed as a `dyn Fn` becomes a function pointer. The reference keeps the closure.
- `#[track_caller]` is ignored, so a panic has no location.
- `main` skips std's `enter_main` and `leave_main`, so what it prints isn't buffered.
- `repr(packed)` is ignored, and so is `repr(C)` on an enum.
- An inherent method whose `self` is like `&Arc<Self>` isn't found by a method call.
- A negative `$l:literal` isn't one operand, `$i:ident` misses some keywords, and `<-` and `...` are two tokens.
- A `MutDyn<D>` isn't reborrowed if `D` is a parameter, so stage 0 skips four methods of `&mut dyn Iterator`.
- A borrowed constant that has to be computed is kept in a thread local, so a `&'static` to it lasts only as long as that thread. So a program from stage 0 should stay on one thread, though it can start more.
- A cast's type doesn't reach a literal in a block or a branch, so `{ 1.00000006 } as f32` rounds twice.
- Stage 0 goes on as if an item whose header it refuses weren't there. So a method with an `impl Trait` parameter gives way to one of that name behind `Deref`, and a refused impl of `Drop` never runs.
- An impl's method can call the wrong impl, or trap, if it reorders the trait's bounds and spells out an associated type in one, as `u8` for `Self::Item`.
- In a function, `&S { a: 5, ..BASE }` and `&[&*&1, &2]` stay on the stack, so a `&'static` to either dangles.
- In a constant, a write through `&UnsafeCell::new(0)` crashes.
- A pattern that moves out of an array of `&mut` is an internal error.

## Programs with no verdict

Of the failures in `Prelude/Failures`, only `invalid` says that a program is wrong. Some valid forms get it too, such as a closure or a constructor as a function pointer, an item in an inner block, an `async` block, `(a, _) = ..`, a program's own `Index` on an array, and cloning a closure that isn't `Copy`. So do most of the built-in macros, such as `concat!`, and those that use them, such as `debug_assert!`.

`no_fuel` means that a recursion went too deep, and `internal_error` is a bug here. `undecided` means that the rule is too subtle to state briefly, or isn't written yet, which is so for:

**Names**

- An array length that needs more than constants and simple arithmetic
- A macro that declares a variable outside a block
- A named impl, an associated type that is generic in more than lifetimes or an `impl Trait`
- A bound like `Iterator<Item: Copy>`, a const parameter's default, a `const` block or an `extern crate`
- A macro in a body that names one of that body's variables
- An alias or a default that repeats a `_`
- An associated type as the name in a struct literal or pattern
- An `extern "C" fn`, as an item or a type, and an `extern` block of any language but Rattle
- An `extern "Rattle"` item or its definition in a body, and a `#[global_allocator]` in a `mod { .. }`

**Traits**

- Whether a future is `Send` or `Sync`
- A `where` clause that is false and has no parameter
- A bound with unknown types that both a `where` clause and something else could meet. In `core`, and in `stage0/`, the clause wins.
- A bound whose unknown type could be a slice or a `dyn`
- An impl whose bounds can each hold, but not together
- A bound that needs itself, or that stays ambiguous with all its types known
- An associated type that is given twice

**Typing**

- Branches where a later one's type would coerce the earlier ones
- Dereferencing a raw pointer to `!`
- Dereferencing a box at a later point of the text than a move out of it
- In the dialect, a generic value that isn't known to have `Drop`
- A `dyn` that leaves out an associated type, or whose traits have `Self` as an argument
- Calling a `dyn` that has `FnOnce` only as a supertrait
- A call through a `dyn` to a method that names `Self` again, or takes `self` by value
- A pattern that moves out of an array that has a drop, or binds an array's `rest @ ..` by value

**Encoding**

- A static, or a number in a pattern, that is a NaN or has control flow, a `let`, a call of anything but a `const fn`, a field access, a trait's method or constant, or a `dyn`

## Running it

`./check.sh` checks it, `tests/` has its cases, and `stage0/README.md` says how to compile a program with it.
