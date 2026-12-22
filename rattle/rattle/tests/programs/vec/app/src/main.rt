// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Node::clone` and `Vec::clone` call each other, though `Vec` was compiled and proved first.

use core::marker::Model;
use vec::Vec;

#[derive(Drop)]
#[total]
struct Node {
    value: u8,
    children: Vec<Node>,
}

impl Model for Node {
    ghost Value = { specs.Node };
    ghost Node = { λ value children. specs.node value children };
    ghost any = { specs.node 0 [] };
}

impl Clone for Node {
    ghost is_clone = { λ original clone. clone ≡ original };

    #[total]
    fn clone(&self) -> Node {
        Node { value: self.value, children: self.children.clone() }
    }
}

impl Node {
    #[total]
    fn new(value: u8) -> Node
        ensures { result ≡ specs.node value [] }
    {
        Node { value, children: Vec::new() }
    }

    #[total]
    fn sum(&self) -> u8
        requires { specs.sum self.now < 256 }
        ensures { result ≡ specs.sum self.now }
    {
        let mut total = self.value;
        let mut index = 0;
        while index < self.children.len() {
            total += self.children.at(index).sum();
            index += 1;
        }
        total
    }
}

#[total]
fn main() -> u8
    ensures { result ≡ 33 }
{
    let mut tree = Node::new(1);
    tree.children.push(Node::new(2));
    tree.children.push(Node::new(3));

    let subtree = tree.clone();
    tree.children.at_mut(0).children.push(subtree);

    // Writing to the copy leaves the original as it was.
    let mut copy = tree.clone();
    copy.children.at_mut(0).children.at_mut(0).value = 10;
    tree.sum() + copy.sum()
}
