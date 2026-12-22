// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uses another crate's recursive types as keys, and states a claim about one.

use rings::{Expr, around};
use trees::{Node, empty_folder};

fn leaf(value: u32) -> Node {
    Node {
        value,
        children: Vec::new(),
    }
}

fn copy(node: &Node) -> Node
    ensures { result ≡ node.now }
{
    node.clone()
}

/// Only private fields close this ring.
fn is_block(expr: &Expr<u8>) -> bool {
    matches!(expr, Expr::Block(_))
}

fn main() -> u8 {
    let mut root = leaf(1);
    root.children.push(leaf(3));
    root.children.push(leaf(2));
    root.children.sort();

    let folder = empty_folder();
    let are_equal = copy(&root) == root && folder == empty_folder();
    let block = around(7, Expr::Atom(1u8));
    let has_block = is_block(&block) && Expr::Atom(2) < block;
    if are_equal && has_block && leaf(0) < root { 0 } else { 1 }
}
