// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fields of an associated type that takes a lifetime.

pub trait Lend {
    type Item<'a>;

    fn lend<'a>(byte: &'a u8) -> Self::Item<'a>;
}

impl Lend for u8 {
    type Item<'a> = &'a u8;

    fn lend<'a>(byte: &'a u8) -> &'a u8 {
        byte
    }
}

pub struct Holder<'a, L: Lend> {
    pub item: L::Item<'a>,
    pub count: u8,
}

pub enum Either<'a, 'b, L: Lend> {
    Held(Holder<'a, L>),
    Maybe(Option<L::Item<'b>>),
}

pub fn hold<'a, L: Lend>(byte: &'a u8) -> Holder<'a, L> {
    Holder {
        item: L::lend(byte),
        count: 1,
    }
}

pub fn take<'a, L: Lend>(holder: Holder<'a, L>) -> L::Item<'a>
    ensures { result ≡ holder.item }
{
    let Holder { item, count: _ } = holder;
    item
}

pub fn second<'a, 'b, L: Lend>(item: L::Item<'b>) -> Either<'a, 'b, L> {
    Either::Maybe(Some(item))
}

pub fn read(holder: &Holder<'_, u8>) -> u8
    ensures { result ≡ holder.now.item.now }
{
    *holder.item
}

pub fn round_trip(byte: u8) -> u8 {
    *take(hold::<u8>(&byte))
}
