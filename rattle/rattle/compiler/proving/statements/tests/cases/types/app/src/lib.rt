// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each form of type. The last crate's specs check what these mean.

use alloc::{Box, MaybeNan, Model, Option, Pair, Sync, Vec};

pub struct Scalars {
    pub small: u8,
    pub signed: i32,
    pub size: usize,
    pub float: f64,
    pub maybe: MaybeNan<f32>,
    pub pointer: *mut u8,
}

pub struct Wrapper((u8, bool), [u8; 2]);

pub struct Range {
    pub start: usize,
    pub end: usize,
    ghost ordered: { start ≤ end },
}

pub struct Holder<'a, T, U> {
    pub shared: &'a T,
    pub unique: &'a mut U,
    pub slice: &'a [T],
}

pub struct Outer<'a>(pub Option<Holder<'a, u8, bool>>);

pub enum Tree<T> {
    Node(T, Box<Tree<T>>, Box<Tree<T>>),
    Leaf,
}

/// antt has no nested data types, so the specs give these two their values.
pub enum Forked {
    Leaf(u8),
    Node(Box<Pair<Forked>>),
}

impl Model for Forked {
    ghost Value = { specs.Forked };
    ghost Leaf = { λ x. specs.leaf x };
    ghost Node = { λ pair. specs.node pair.left pair.right };
}

pub struct Rose {
    pub value: u8,
    pub children: Vec<Rose>,
}

impl Model for Rose {
    ghost Value = { ℕ };
    ghost Rose = { λ value children. specs.total value children };
    ghost any = { 0 };
}

pub fn first(range: Range, parts: (u8, &mut [u8])) -> Option<usize>
    ensures { range.start ≤ parts.0 }
{
    Option::None
}

pub trait Show {
    ghost limit: { ℕ } = { 10 };

    fn show(&self) -> u8
        ensures { result < limit };
}

pub struct Code<'a, T> {
    pub step: fn(&mut T, fn(&u8) -> &u8) -> T,
    pub shown: &'a (dyn Show + Sync),
}
