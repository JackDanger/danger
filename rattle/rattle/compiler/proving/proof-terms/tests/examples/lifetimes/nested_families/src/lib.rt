// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic associated types that are given others, with lifetimes inside.

pub trait Lend {
    type Item<'a>;
}

pub trait Family {
    type Of<X>;

    fn wrap<X>(it: X) -> Self::Of<X>;

    fn unwrap<X>(it: Self::Of<X>) -> X;
}

pub trait Source {
    type Item<'a>
    where
        Self: 'a;

    fn lend(&self) -> Self::Item<'_>;
}

pub trait Pairs {
    type Of<X, Y>;
}

fn same<T>(it: T) -> T {
    it
}

fn needs<L: Lend>() {}

pub fn wrapped<'a, F: Family, L: Lend>(it: L::Item<'a>) -> F::Of<L::Item<'a>> {
    F::wrap(it)
}

pub fn wrapped_twice<'a, F: Family>(it: &'a u8) -> F::Of<F::Of<&'a u8>> {
    F::wrap(F::wrap(it))
}

pub fn passed<'a, P: Pairs, L: Lend>(
    it: P::Of<&'a u8, Option<L::Item<'a>>>,
) -> P::Of<&'a u8, Option<L::Item<'a>>> {
    same(it)
}

pub fn to_a_closure<'a, F, L, W>(work: &W, it: F::Of<L::Item<'a>>, byte: &'a u8)
where
    F: Family,
    L: Lend,
    W: for<'b> Fn(F::Of<L::Item<'b>>, &'b u8) + Unconditional,
{
    work(it, byte)
}

pub fn fixed_as_one<F: Family, L: for<'a> Lend<Item<'a> = F::Of<&'a u8>>>() {
    needs::<L>()
}

pub fn fixed_as_two<F: Family, M: Lend, L: for<'a> Lend<Item<'a> = F::Of<M::Item<'a>>>>() {
    needs::<L>()
}

pub fn fixed_and_used<'b, F, S>(source: &'b S) -> &'b u8
where
    F: Family,
    S: for<'a> Source<Item<'a> = F::Of<&'a u8>>,
{
    F::unwrap(source.lend())
}

pub fn fixed_inside<'b, F, S>(source: &'b S) -> F::Of<&'b u8>
where
    F: Family,
    S: for<'a> Source<Item<'a> = (F::Of<&'a u8>, u8)>,
{
    same(source.lend()).0
}
