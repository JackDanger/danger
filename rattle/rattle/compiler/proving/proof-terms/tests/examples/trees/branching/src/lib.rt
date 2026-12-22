// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Public types that recur through more than a `Box`. No clause sees their fields, but they are safe to use.

pub trait Weighs {
    fn weight(&self) -> u8;
}

#[derive(Clone, Drop)]
pub enum Tree {
    Leaf(u8),
    Fork(Branches),
}

/// Other crates can't see that this leads back to a `Tree`.
#[derive(Clone, Drop)]
pub struct Branches {
    pub count: u8,
    left: Option<Box<Tree>>,
}

impl Branches {
    pub fn new(left: Tree) -> Self {
        Branches {
            count: 1,
            left: Some(Box::new(left)),
        }
    }
}

#[derive(Drop)]
pub struct Chain {
    pub value: u8,
    pub next: Option<Box<Chain>>,
}
