// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An inherited default stays total where it rests on derived methods. The crate has no mark.

use std::fmt::Debug;

pub trait Shape: Clone + Debug {
    type Part: Drop;

    #[total]
    fn sides(&self) -> u8 {
        4
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Square {
    width: u8,
}

#[derive(Drop)]
pub struct Corner(u8);

impl Shape for Square {
    type Part = Corner;
}

#[total]
pub fn sides_of(square: &Square) -> u8 {
    square.sides()
}

pub struct Fuse {
    pub is_lit: bool,
}

impl Drop for Fuse {
    fn drop(&mut self)
        total_if { self.is_lit ≡ false }
    {}
}

pub struct Both<A, B>(core::marker::PhantomData<(A, B)>);

impl<A: Drop, B> Drop for Both<A, B> {
    #[total]
    fn drop(&mut self) {}
}

/// Its drop gets `Fuse`'s condition in place of a mark.
#[derive(Drop)]
pub struct Wick(Both<u8, Fuse>);

impl Shape for u8 {
    type Part = Wick;
}
