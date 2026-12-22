// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Deriving `Clone` with `Copy` owes no proof, in a crate that has no tactic of its own.

#[derive(Clone, Copy)]
pub struct Nothing;

#[derive(Clone, Copy)]
pub struct Pair(pub u8, pub u64);

#[derive(Clone, Copy)]
pub enum Side {
    Left,
    Right(Pair),
}

#[derive(Clone, Copy)]
pub struct Both<T> {
    pub one: T,
    pub other: T,
}

#[derive(Clone, Copy)]
pub struct Lent<'a>(pub &'a Pair);

pub fn copied(sides: &[Side]) -> Vec<Side> {
    sides.to_vec()
}
