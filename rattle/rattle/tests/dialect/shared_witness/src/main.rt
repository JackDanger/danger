// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two bounds that share a supertrait agree on a type that holds its associated type's witness.

#![dialect(Rust)]

trait Length {
    type Bytes;
}

impl Length for u8 {
    type Bytes = [u8; 1];
}

struct Block<N: Length>(N::Bytes);

trait HasSize {
    type Size: Length;
}

trait Makes: HasSize {
    fn make(&self) -> Block<Self::Size>;
}

trait Takes: HasSize {
    fn take(&self, block: Block<Self::Size>) -> u8;
}

trait Both: Makes + Takes {}

impl HasSize for bool {
    type Size = u8;
}

impl Makes for bool {
    fn make(&self) -> Block<u8> {
        Block([0])
    }
}

impl Takes for bool {
    fn take(&self, block: Block<u8>) -> u8 {
        block.0[0]
    }
}

impl Both for bool {}

fn by_bounds<T: Takes + Makes>(it: &T) -> u8 {
    it.take(it.make())
}

fn by_a_trait<T: Both>(it: &T) -> u8 {
    it.take(it.make()) | by_bounds(it)
}

fn by_a_binding<T: Takes, M: Makes<Size = T::Size>>(taker: &T, maker: &M) -> u8 {
    taker.take(maker.make())
}

fn by_a_later_bound<M: Makes<Size = N>, N: Length>(maker: &M) -> Block<N> {
    maker.make()
}

fn with_no_bound<T: Takes<Size = N>, M: Makes<Size = N>, N>(taker: &T, maker: &M) -> u8 {
    by_a_binding(taker, maker)
}

fn by_an_impl<M: Makes<Size = u8>>(maker: &M) -> u8 {
    by_a_later_bound(maker).0[0]
}

fn main() -> u8 {
    by_a_trait(&true) | with_no_bound(&true, &true) | by_an_impl(&true)
}
