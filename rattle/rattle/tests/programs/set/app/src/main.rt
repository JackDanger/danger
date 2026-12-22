// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It is proved from `Tree`'s contracts, which have neither its fields nor its invariant.

use core::mem;
use tree::Tree;

#[derive(Drop)]
pub struct Named {
    pub name: u8,
    pub tree: Tree,
}

#[total]
fn finds_what_it_added(it: &mut Named, key: u8) -> bool
    ensures { result ≡ true }
{
    it.tree.insert(key);
    it.tree.contains(key)
}

#[total]
fn main() -> u8
    ensures { result ≡ 1 }
{
    let mut it = Named { name: 0, tree: Tree::new(5) };
    it.tree.insert(2);

    let is_found = finds_what_it_added(&mut it, 3);
    mem::forget(it);

    if is_found {
        return 1;
    }
    0
}
