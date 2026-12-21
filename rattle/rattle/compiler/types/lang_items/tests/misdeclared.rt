// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// This crate stands in for `core`. Only the first two lang items after the prelude are right.

#[lang = "prelude"]
mod prelude {}

#[lang = "non_null"]
struct NonNull<T>;

#[lang = "deref"]
trait Deref {
    type Target;

    fn deref(&self) -> &Self::Target;

    final fn extra(&self) {}
}

#[lang = "option"]
enum OneVariant<T> {
    Some(T),
}

#[lang = "result"]
enum Swapped<T, E> {
    Ok(E),
    Err(T),
}

#[lang = "ref_slice"]
struct NoLength<'a, T>(&'a T);

#[lang = "range"]
struct PrivateFields<T>(T, T);

#[lang = "copy"]
trait ExtraMethod {
    fn extra();
}

#[lang = "clone"]
trait NoMethod {}

#[lang = "drop"]
trait NoReceiver {
    fn drop();
}

#[lang = "default"]
trait OtherName {
    fn new() -> Self;
}

#[lang = "from"]
trait DefaultBody<T> {
    fn from(value: T) -> Self {
        loop {}
    }
}

#[lang = "neg"]
trait NoOutput {
    fn neg(self) -> u8;
}

#[lang = "not"]
trait GenericMethod {
    type Output;

    fn not<T>(self) -> Self::Output;
}

#[lang = "fn"]
trait NoArguments<A> {
    type Output;

    fn call(&self) -> Self::Output;
}

#[lang = "partial_ord"]
trait NoOrdering {
    fn partial_cmp(&self, other: &Self) -> OneVariant<u8>;
}

#[lang = "deref_mut"]
trait LongerLifetime: Deref {
    fn deref_mut(&mut self) -> &'static mut u8;
}

#[lang = "deref_move"]
trait NoSupertrait {
    type Target;

    fn deref_move(self) -> Self::Target;
}

#[lang = "allocate"]
fn no_parameter() -> NonNull<u8> {
    loop {}
}

#[lang = "drop_for_copy"]
impl<T: ExtraMethod> NonNull<T> {}
