// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// If this impl were allowed, a `Hidden` could turn any borrow into a `'static` one.

trait Family {
    type Member;
}

struct Hidden<T: Family>(T::Member);

impl<'a> Family for u8 {
    type Member = &'a u8;
}

trait Lends<'a> {
    type Item;
}

struct AtOne<T>(T);

impl<'a, T: Lends<'a>, U> Family for AtOne<T>
where
    T::Item: Family<Member = U>,
{
    type Member = U;
}

struct AtAny<T>(T);

impl<'a, T: for<'b> Lends<'b>, U> Family for AtAny<T>
where
    <T as Lends<'a>>::Item: Family<Member = U>,
{
    type Member = U;
}

// This one is fine.
impl<'a, T: for<'b> Lends<'b>, U> Family for &'a AtAny<T>
where
    <T as Lends<'a>>::Item: Family<Member = U>,
{
    type Member = U;
}
