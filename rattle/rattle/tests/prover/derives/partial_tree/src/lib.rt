// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's `#[partial]` cancels its crate's mark for a derived `Debug` too.

#![total]

use std::fmt::{Debug, Formatter, Result};

#[derive(Debug, Drop)]
#[partial]
pub enum Tree {
    Leaf,
    Node(Box<Tree>),
}

/// This one ends anyway.
#[derive(Debug, Drop)]
#[partial]
pub struct Flat(u8);

pub fn show(flat: &Flat, out: &mut Formatter<'_>) -> Result {
    flat.fmt(out)
}

#[partial]
pub fn show_tree(tree: &Tree, out: &mut Formatter<'_>) -> Result {
    tree.fmt(out)
}
