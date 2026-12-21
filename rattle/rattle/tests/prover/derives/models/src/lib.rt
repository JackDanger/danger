// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derive on a type with a model reads the fields back from that model.

use core::marker::{Model, PhantomData};

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Id(u32);

impl Model for Id {
    ghost Value = { ℕ };
    ghost Id = { λ number. number };
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Pair(u8, i8);

impl Model for Pair {
    ghost Value = { ℕ × ℤ };
    ghost Pair = { λ first second. (first, second) };
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Span {
    start: u32,
    end: u32,
    ghost is_ordered: { start ≤ end },
}

impl Model for Span {
    ghost Value = { ℕ × ℕ };
    ghost Span = { λ start end. (start, end) };
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Entry<T> {
    id: Id,
    item: T,
    is_live: bool,
}

impl<T> Model for Entry<T> {
    ghost Value = { specs.Entry T };
    ghost Entry = { λ id item is_live. record { id = id; item = item; is_live = is_live } };
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Handle<T>(u16, PhantomData<T>);

impl<T> Model for Handle<T> {
    ghost Value = { ℕ };
    ghost Handle = { λ number _. number };
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Slot {
    Free,
    Taken(u8),
}

impl Model for Slot {
    ghost Value = { Option ℕ };
    ghost Free = { None };
    ghost Taken = { λ it. Some it };
}
