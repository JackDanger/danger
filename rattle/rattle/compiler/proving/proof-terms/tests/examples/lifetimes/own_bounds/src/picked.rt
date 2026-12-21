// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method assumes `T: 'a` even if its own bounds name `'a`, so that a caller picks that with its types.

pub trait Each {
    type Item;
}

trait Count<A> {
    fn count<I: Each<Item = A>>(all: &I);
}

impl<'a, T> Count<&'a T> for u8 {
    fn count<I: Each<Item = &'a T>>(_: &I) {}
}

pub trait Pass<T> {
    fn pass<'a, I: Each<Item = &'a T>>(all: &I)
    where
        T: 'a;

    fn by_default<'a, I: Each<Item = &'a T>>(all: &I)
    where
        T: 'a,
    {
        Self::pass(all)
    }

    fn shortened<'a, I: Each<Item = &'a u8>>(it: &'a &u8, _: &I) -> &'a u8 {
        *it
    }
}

impl<T> Pass<T> for u8 {
    fn pass<'a, I: Each<Item = &'a T>>(all: &I)
    where
        T: 'a,
    {
        <u8 as Count<&'a T>>::count(all)
    }
}

fn by_a_bound<'a, T: 'a, P: Pass<T>, I: Each<Item = &'a T>>(all: &I) {
    P::by_default(all)
}

fn with_an_impl<'a, T: 'a, I: Each<Item = &'a T>>(all: &I) {
    by_a_bound::<T, u8, I>(all)
}

/// Neither it nor its impl assumes that `'b` outlives anything.
trait Nested {
    fn nested<'a, 'b, I: Each<Item = &'b u8>>(it: &'a &'b u8, all: &I) -> &'a &'b u8;
}

impl Nested for u8 {
    fn nested<'a, 'b, I: Each<Item = &'b u8>>(it: &'a &'b u8, _: &I) -> &'a &'b u8 {
        it
    }
}

fn any_nested<N: Nested>() {}

fn one_nested() {
    any_nested::<u8>()
}
