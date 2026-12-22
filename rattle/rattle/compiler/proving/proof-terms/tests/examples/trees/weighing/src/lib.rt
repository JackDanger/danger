// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uses another crate's types whose fields no clause can see.

use branching::{Branches, Chain, Tree, Weighs};

#[derive(Drop)]
pub struct Garden {
    tree: Tree,
}

impl Weighs for Garden {
    fn weight(&self) -> u8 {
        match self.tree {
            Tree::Leaf(weight) => weight,
            Tree::Fork(_) => 0,
        }
    }
}

pub fn fork(branches: Branches) -> Tree {
    Tree::Fork(branches)
}

pub fn clear(chain: &mut Chain) {
    chain.value = 0;
    if let Some(next) = &mut chain.next {
        clear(next);
    }
}

pub fn twins(_one: &Tree, _other: &Tree)
    requires { _one.now ≡ _other.now }
{}
