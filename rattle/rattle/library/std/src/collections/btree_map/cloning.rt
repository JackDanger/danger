// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cloning a tree, with a contract.

ghost { from Rattle.core.specs.Traits.Clone use AreClones };
ghost { from Rattle.std.specs.Collections.BTree use IsEntryClone };
ghost { from Rattle.std.specs.Collections.Nodes.Balance use IsEven };
ghost { from Rattle.std.specs.Collections.Nodes use shape_of };

use super::RawMap;
use super::node::Node;
use super::row::Row;
use super::search::NO_TREND;
use crate::vec::Vec;

impl<K: Clone, V: Clone> RawMap<K, V> {
    #[inline]
    pub(crate) fn duplicate(&self) -> RawMap<K, V>
        ensures clones { AreClones (IsEntryClone K-Clone.is_clone V-Clone.is_clone) self.now.entries result.entries }
        ensures len { result.len ≡ self.now.len }
        ensures valid { specs.clone.IsEquality K-Clone.is_clone → specs.raw_tree.KeepsValid self.now result }
    {
        if self.len == 0 {
            return RawMap::new();
        }
        RawMap {
            root: duplicate(&self.root),
            len: self.len,
            insertions: NO_TREND,
            removals: NO_TREND,
        }
    }
}

#[inline(always)]
fn duplicate<K: Clone, V: Clone>(node: &Node<K, V>) -> Node<K, V>
    requires { IsEven (shape_of node.now) }
    ensures shape { shape_of result ≡ shape_of node.now }
    ensures clones { AreClones (IsEntryClone K-Clone.is_clone V-Clone.is_clone) node.now.all result.all }
{
    if node.children.is_empty() {
        return Node {
            entries: node.entries.duplicate(),
            children: Vec::new(),
        };
    }
    duplicate_inner(node)
}

/// It clones the entries in the order of their keys.
#[inline(never)]
fn duplicate_inner<K: Clone, V: Clone>(node: &Node<K, V>) -> Node<K, V>
    requires { IsEven (shape_of node.now) × 0 < length node.now.below }
    ensures shape { shape_of result ≡ shape_of node.now }
    ensures clones { AreClones (IsEntryClone K-Clone.is_clone V-Clone.is_clone) node.now.all result.all }
{
    let own = &node.entries;
    let originals = node.children.as_slice();
    let count = own.len();

    let mut entries = Row::with_capacity(count);
    let mut children = Vec::with_capacity(originals.len());
    let mut index = 0;
    loop {
        let child = duplicate(&originals[index]);
        children.push(child);
        if index == count {
            return Node { entries, children };
        }
        let (key, value) = own.at(index);
        entries.push((K::clone(key), V::clone(value)));
        index += 1;
    }
}
