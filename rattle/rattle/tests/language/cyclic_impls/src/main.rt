// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A search that fails in a cycle of impls leaves budget for the next bound, so `Pair` is met.

trait Cyclic {
    type Item;
}

trait Other {
    type Item;
}

trait Pair {
    type First;
}

struct Outer<T>(T);

struct Inner<T>(T);

struct Both<A, B>(A, B);

impl<A: Cyclic, B: Other> Pair for Both<A, B> {
    type First = u8;
}

impl<T> Cyclic for Outer<T>
where
    Inner<T>: Cyclic,
{
    type Item = u8;
}

impl<T> Cyclic for Inner<T>
where
    Inner<T>: Cyclic,
{
    type Item = u8;
}

fn first<U: Other>(_: <Both<Outer<U>, U> as Pair>::First)
where
    Outer<U>: Cyclic,
{}

fn main() {}
