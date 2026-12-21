// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derived impl that needs its type's bounds has a proof.

use std::collections::BTreeSet;

pub trait Job {}

impl Job for u8 {}

pub struct Guard<J: Job>(J);

impl<J: Job + Drop> Drop for Guard<J> {
    fn drop(&mut self);
}

#[derive(Drop)]
pub struct Holder<J: Job>(Guard<J>);

#[derive(Clone, Drop, PartialEq)]
pub struct Plain<J: Job>(J);

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Ordered<T: Copy + Ord>(Option<T>, T);

pub trait Source {
    type Out;
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub struct Key(u8);

/// The set's type needs `Key`'s derived `Ord`.
#[derive(Clone, Drop)]
pub struct Seen<S: Source>(Option<S::Out>, BTreeSet<Key>);

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord)]
pub struct Bytes<S: Source<Out = u8>>(S, S::Out);

fn main() {
    let _holder = Holder(Guard(1u8));
    let plain = Plain(2u8);
    let _is_same = plain.clone() == plain;
}
