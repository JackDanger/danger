// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Fields that have a lifetime only by an associated type.

trait Source { type Out; }
struct Holder<T: Source> { held: T::Out }
enum Either<T: Source> { Left(T::Out), Right(T::Out) }

fn set<'a, T: Source<Out = &'a mut u8>>(it: Holder<T>) { let Holder { held } = it; *held = 7 }
fn bad_take<'a, T: Source<Out = &'a mut u8>>(it: Holder<T>) -> &'static mut u8 {
    let Holder { held } = it;
    held
}

fn get<'a, T: Source<Out = &'a u8>>(it: &Holder<T>) -> &'a u8 { it.held }
fn bad_get<'a, T: Source<Out = &'a u8>>(it: &Holder<T>) -> &'static u8 { it.held }

fn put<'a, T: Source<Out = &'a u8>>(it: &mut Holder<T>, new: &'a u8) { it.held = new }
fn bad_put<'a, T: Source<Out = &'a u8>>(it: &mut Holder<T>) { let x = 1; it.held = &x; }

fn make<'a, T: Source<Out = &'a u8>>(held: &'a u8) -> Either<T> { Either::Left(held) }
fn bad_make<'a, T: Source<Out = &'a u8>>() -> Either<T> { let x = 1; Either::Right(&x) }
