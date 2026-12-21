# Some of Rattle's rules

The reference builds these in, and its source has the rest. `../tests/dialect/README.md` says what the Rust dialect changes.

## Drops

- A type is linear unless it implements `Drop`, and so is a type parameter. A linear value is never dropped. It has to be moved or taken apart, and can't be assigned over.
- `Copy` types, references and `MaybeUninit` implement `Drop`. A tuple, an array or a closure does if its contents do, and a `Box<dyn T>` if the `dyn` lists `Drop`.
- `#[derive(Drop)]` drops the fields in order. Like the other derives, it bounds each type parameter.
- `drop` takes `&mut self`, or `&pin mut self`. After its body the fields are dropped in order, except for a `ManuallyDrop`'s. An array has no fields, so core's body drops its elements.
- A written body, even `{}`, is a destructor, and nothing moves a field out of a type that has one. A pattern that only copies fields leaves the value whole.
- `fn drop(&mut self);` has no body, and is no destructor. It only drops the fields, as the derive does.
- Patterns use up an owned linear struct or enum if they list every field, borrow none and move each linear one. Moving a field out uses a struct up too, unless every field may have been put back. A test of an enum uses up each variant that it doesn't name and that has no linear field. What is left is dropped when the whole would have been. A linear value in a static, even a promoted one, never has to be used up.
- The future of an `async fn` implements `Drop` if each parameter does, unless the function is `#[linear]`.
- `do { .. } finally { .. }` runs the second block at each way out of the first. Canceling at an `await` is a way out. The second block can't jump out, return or await.
- A panic aborts, so nothing is dropped by unwinding.

## Types

- Every type has a size. There is no `Sized` or `?Sized`, so a blanket impl applies to `Self` even in a trait's default methods.
- `&[T]`, `&mut [T]`, `&dyn T`, `&mut dyn T` and `Box<dyn T>` are sugar for the library's structs `RefSlice`, `MutSlice`, `RefDyn`, `MutDyn` and `BoxDyn`. They still reborrow and coerce as references and boxes do, and a slice's methods are inherent to its struct.
- A `dyn` only names bounds. Its methods can be called through a pointer to it, but it implements none of its traits other than `Send`, `Sync` and `Unpin`. It may list several traits, and they may have generic methods.
- A tuple of over 16 fields holds the first 16, and then a tuple of the rest. Code sees that only in its size and its depth. A library's `#[long_tuples]` impl names the rest as a 17th field, and so serves every such tuple. `#[derived]` on a library's empty impl for a tuple acts as a `derive`.
- A function's name has the type of a function pointer. The compiler gives it a type of size 0.
- `MaybeNan<f32>` and `MaybeNan<f64>` take literals and operators as floats do.
- `&pin mut` is a kind of reference, and a field or a parameter may be `pin`. A pinned place can't be moved, or lent as `&mut`, unless its type is `Unpin`. An impl of `Unpin` needs that of each `pin` field. A closure can't pin a variable that it captures.
- `&pin const T` is core's `PinRef<&T>`, and `&pin mut [T]` its `PinRef<&mut [T]>`, whose field only the library can name. What it points to is pinned. Through a pinned reference, a pattern binds a field with no `pin` by a plain one.

## Traits

- An impl may be anywhere in the crate of its type or its trait.
- Core's blanket impls with a `#[lang]` overlap nothing, and serve only a type that has no other. Those that `FnPtr` bounds serve only function pointers, and come before the rest.
- An impl's method has the trait's bounds, even if it lists fewer, or lists them in another order. Reordering can go wrong if a bound also spells out an associated type, as [the README](README.md) says.
- `Copy` doesn't need `Clone`, though the compiler refuses a program's `impl Copy` without it. A `Copy` type with no impl or bound of `Clone` is cloned by copying it. So in the library, a written `clone` is skipped where the only bound is `T: Copy`.
- A derived `clone` copies a type that derives `Copy` and has no type parameters. Otherwise it clones each field.
- `Drop::drop` is never found as a method, so another trait's `drop` isn't ambiguous. The compiler refuses such a call.
- A crate may write `impl !Send`, `!Sync` or `!Unpin` for its own type.
- `Fn`, `FnMut` and `FnOnce` aren't supertraits of each other, and each has its own `Output`. A closure implements each one that its use of its captures allows, and a safe function pointer all three. A struct, an enum or a reference may have written impls.
- Moving out of `*x` calls `DerefMove`, which `Box` implements, and which only the library can. `Box` is otherwise an ordinary struct.
- `await` takes a `Future`, and ends by calling `finish`. The compiler also takes an `IntoFuture`, which the reference doesn't yet.
- Method lookup finds core's methods as well as those of a program's own traits, so adding one to core can change what a call means.

## Items

- `main` returns a `u8`, which is the exit status. The compiler allows other types too.
- An `extern "Rattle"` block has to be `unsafe`. It declares types with no fields, which aren't `Sync`, and functions with no body, which are `unsafe` unless they are marked `safe`. A later crate's `#[unsafe(defines(f))] fn` has no name, and is the body of `f`. Only proofs read such an alias.
- A `#[global_allocator]` static is also passed to `::std::global_allocator!`, or to `alloc`'s if the crate has no `std`. A crate with `main` and no such static calls `::std::default_allocator!()`, if it has `std`.
- A constant is evaluated at each use, so an overflow in one is undefined. The compiler refuses it.

## Operators

- Overflow, division by zero, an index past the end and a cast that changes an integer's value are undefined.
