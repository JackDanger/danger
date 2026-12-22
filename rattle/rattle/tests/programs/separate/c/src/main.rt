// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Tree::score` calls `b`, which calls `a`, which calls `Tree::score`. This crate proves that the cycle
//! ends, and what it returns, from the others' contracts alone.

use b::{Pair, Score};
use core::marker::Model;

#[derive(Drop)]
#[total]
enum Tree {
    Leaf(u8),
    Node(Box<Pair<Tree>>),
}

impl Model for Tree {
    ghost Value = { specs.Tree };
    ghost Leaf = { specs.leaf };
    ghost Node = { λ pair. specs.node pair.0 pair.1 };
}

impl Score for Tree {
    ghost value = { specs.largest_leaf };

    #[total]
    fn score(&self) -> u8 {
        match self {
            Tree::Leaf(x) => *x,
            Tree::Node(pair) => pair.score(),
        }
    }
}

#[total]
fn node(left: Tree, right: Tree) -> Tree
    ensures { result ≡ specs.node left right }
{
    Tree::Node(Box::new(Pair::new(left, right)))
}

#[total]
fn main() -> u8
    ensures { result ≡ 42 }
{
    let tree = node(node(Tree::Leaf(7), Tree::Leaf(41)), Tree::Leaf(9));
    tree.score() + b::baseline()
}
