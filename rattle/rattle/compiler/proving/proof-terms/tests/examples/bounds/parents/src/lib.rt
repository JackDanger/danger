// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Passes an `unsafe trait`'s impl for a type with parameters or several lifetimes.

pub unsafe trait Pool {
    ghost heap: { specs.Model → specs.Model } = { λ it. it };

    fn size(&self) -> u8;
}

pub struct Base;

unsafe impl Pool for &Base {
    fn size(&self) -> u8 {
        1
    }
}

#[derive(Drop)]
pub struct Over<P>(P);

unsafe impl<P: Pool> Pool for &Over<P> {
    fn size(&self) -> u8 {
        self.0.size()
    }
}

/// Its name keeps its parents' members.
pub struct Either<P: Pool, Q: Pool, const N: usize>(P, Q);

unsafe impl<P: Pool, Q: Pool, const N: usize> Pool for Either<P, Q, N> {
    fn size(&self) -> u8 {
        self.0.size() | self.1.size()
    }
}

fn size_of<P: Pool>(pool: &P) -> u8 {
    pool.size()
}

pub fn open_parent<P: Pool + Drop>(parent: P) -> u8 {
    let over = Over(parent);
    size_of(&&over)
}

pub fn two_lifetimes(parent: &Base) -> u8 {
    let over = Over(parent);
    size_of(&&over)
}

pub fn nested<P: Pool>(inner: &Over<P>) -> u8 {
    let outer = Over(inner);
    open_parent(&outer)
}

pub fn two_parents<P: Pool, Q: Pool, const N: usize>(either: &Either<Q, &Over<P>, N>) -> u8 {
    size_of(either)
}

pub fn in_a_closure<P: Pool>(over: &Over<P>) -> u8 {
    let measure = || size_of(&over);
    measure()
}

pub trait Setup {
    type Parent: Pool;
}

pub fn associated<S: Setup>(over: &Over<S::Parent>) -> u8 {
    size_of(&over)
}
