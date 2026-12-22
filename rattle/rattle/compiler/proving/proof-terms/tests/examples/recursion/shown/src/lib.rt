// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No clause sees the fields of a type that recurs through `Placed`, but it may implement a trait that has clauses.

#![dialect(Rust)]

use std::fmt;

struct Placed<T> {
    node: T,
    line: u32,
}

enum Tree {
    Leaf(u8),
    Branch(Vec<Placed<Tree>>),
}

impl fmt::Display for Tree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tree::Leaf(value) => write!(f, "{value}"),
            Tree::Branch(all) => {
                for child in all {
                    write!(f, "({} at {})", child.node, child.line)?;
                }
                Ok(())
            }
        }
    }
}

impl fmt::Write for Tree {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        *self = Tree::Leaf(text.len() as u8);
        Ok(())
    }
}

fn shown(tree: &Tree) -> String {
    tree.to_string()
}
