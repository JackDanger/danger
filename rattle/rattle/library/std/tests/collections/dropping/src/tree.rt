// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its drop ends, since it asks only that each member is smaller.

use std::collections::BTreeMap;
use std::marker::Model;

#[derive(Drop)]
pub struct Tree {
    members: BTreeMap<u8, Tree>,
}

/// A contract sees how many trees are below it.
impl Model for Tree {
    ghost Value = { ℕ };
    ghost Tree = { λ members. specs.count members };
    ghost any = { 0 };
}

impl Tree {
    pub fn leaf() -> Tree {
        Tree {
            members: BTreeMap::new(),
        }
    }

    pub fn around(member: Tree) -> Tree {
        let mut members = BTreeMap::new();
        members.insert(0, member);
        Tree { members }
    }
}
