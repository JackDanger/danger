// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A caller may meet each `where` with `Short`, whose borrow would then pass for a `'static` one.

trait Lends<'a> {
    fn lend(&self) -> &'a u8;
}

trait Forever: Lends<'static> {}

trait Always: for<'a> Lends<'a> {}

trait Gives {
    type Out: Lends<'static> + Copy;
}

#[derive(Clone, Copy)]
struct Holder<'x>(&'x u8);

impl<'a> Lends<'a> for Holder<'_> {
    fn lend(&self) -> &'a u8 {
        &1
    }
}

impl<'x> Lends<'x> for Holder<'x> as Short {
    fn lend(&self) -> &'x u8 {
        self.0
    }
}

impl Forever for Holder<'_> {}

impl Always for Holder<'_> {}

impl<'x> Gives for Holder<'x> {
    type Out = Holder<'x>;
}

trait Takes<T: Lends<'static>> {}

impl<'x> Takes<Holder<'x>> for u8 {}

fn of_an_argument<'x>(_it: Holder<'x>) -> impl Takes<Holder<'x>> + Copy where Holder<'x>: Lends<'x> {
    0u8
}

fn of_a_type<'x>(it: Holder<'x>) -> impl Gives<Out = Holder<'x>> + Copy where Holder<'x>: Lends<'x> {
    it
}

// The real type has to last as its own impl says.
fn holds_a_borrow(byte: &u8) -> impl Extends + Copy {
    (byte,)
}

// These are fine.

fn alone(it: Holder<'_>) -> impl Forever + Copy {
    it
}

fn under_binder(it: Holder<'_>) -> impl Always + Copy {
    it
}

fn by_default<'x>(it: Holder<'x>) -> impl Gives<Out = Holder<'x>> + Copy {
    it
}

trait Lasting: 'static {}

impl Lasting for u8 {}

trait Extends: Lasting {}

impl Extends for u8 {}

impl<T: 'static> Lasting for (T,) {}

impl<T: 'static> Extends for (T,) {}

fn captures_more<T: Copy>(byte: &u8, _other: T) -> impl Extends + Copy {
    *byte
}

// A supertrait's `for<..>` has one lifetime in all of its places.

trait Trims: Fn(&u8) -> &u8 {}

impl Trims for fn(&u8) -> &u8 {}

fn hide(f: fn(&u8) -> &u8) -> impl Trims + Copy {
    f
}

fn at_one_lifetime(f: fn(&u8) -> &u8, byte: &u8) -> &u8 {
    hide(f)(byte)
}

fn at_two_lifetimes(f: fn(&u8) -> &u8, byte: &u8) -> &'static u8 {
    hide(f)(byte)
}
