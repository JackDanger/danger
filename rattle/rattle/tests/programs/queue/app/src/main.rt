// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut` goes into a `dyn` closure behind a lock, is split by a crate that the queue never saw, and
//! ends on another thread. `main` still knows the final tree.

#![never_panics]

use tree::{Tree, scan, shift};

fn node<T>(label: T, left: Tree<T>, right: Tree<T>) -> Tree<T>
    ensures { result ≡ specs.node label left right }
{
    Tree::Node(label, Box::new(left), Box::new(right))
}

fn three<T>(top: T, left: T, right: T) -> Tree<T>
    ensures { result ≡ specs.three top left right }
{
    node(top, node(left, Tree::Leaf, Tree::Leaf), node(right, Tree::Leaf, Tree::Leaf))
}

fn rightmost<T>(tree: &Tree<T>) -> Option<&T>
    ensures { specs.value_of result ≡ specs.rightmost tree.now }
{
    let Tree::Node(label, _, right) = tree else {
        return None;
    };
    match rightmost(right) {
        None => Some(label),
        found => found,
    }
}

fn xor(label: &mut u8, above: u8) -> u8
    ensures { (label.new, result) ≡ specs.xor label.old above }
{
    *label ^= above;
    *label
}

fn labels() -> Option<u8>
    ensures { result ≡ Some 15 }
{
    let mut plain = three(1, 2, 4);
    scan(&mut plain, 0, xor);

    let mut boxed = three(Box::new(10), Box::new(20), Box::new(30));
    shift(&mut boxed, Box::new(0));

    Some(*rightmost(&plain)? + **rightmost(&boxed)?)
}

#[never_panics]
fn main() -> u8
    ensures { result ≡ 15 }
{
    labels().unwrap_or(0)
}
