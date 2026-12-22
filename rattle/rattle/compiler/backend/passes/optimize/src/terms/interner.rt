// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each closed term one number.

ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreBelow, Explains, HasArguments, IsHead, IsInOrder, MapsBelow, Means
};
ghost { from Rattle.mir_optimizer.types use terms-node-Node as Node };
ghost { from RattleDenotation.Context use Context };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use super::TermId;
use super::node::{Head, Node, hash_of, mix};
use crate::table::{at, next_index};
use std::collections::HashMap;
use std::marker::Model;

#[derive(Drop)]
pub struct Interner {
    nodes: Vec<Node>,
    by_hash: HashMap<u64, TermId>,
    ghost invariant: { MapsBelow (length nodes) by_hash },
}

impl Model for Interner {
    ghost Value = { List Node };

    ghost Interner = {
        λ nodes by_hash. nodes
    };
}

impl Interner {
    pub fn new() -> Self
        ensures { IsInOrder result }
    {
        Interner {
            nodes: Vec::new(),
            by_hash: HashMap::new(),
        }
    }

    pub fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.nodes.len()
    }

    #[inline]
    pub fn get(&self, term: TermId) -> &Node
        requires { term < length self.now }
        ensures { slice_get self.now term ≡ Some result.now }
    {
        at(self.nodes.as_slice(), term as usize)
    }

    #[inline]
    pub fn find(&self, hash: u64) -> Option<TermId>
        ensures { IfSome result λ term. term < length self.now }
    {
        let term = self.by_hash.get(&hash)?;
        Some(*term)
    }

    pub fn intern(&mut self, head: Head, arguments: &[TermId]) -> TermId
        requires head { IsHead head }
        requires arguments { AreBelow (length self.old) arguments.now }
        requires count { HasArguments head (length arguments.now) }
        ensures grows { length self.old ≤ length self.new }
        ensures has { result < length self.new }
        ensures in_order { IsInOrder self.old → IsInOrder self.new }
        ensures means {
            (c : Context)
            → Explains c self.new
            → Explains c self.old × Means c result head arguments.now
        }
    {
        let (hash, depth) = self.measure(head, arguments);
        if let Some(term) = self.find_same(hash, head, arguments) {
            return term;
        }
        self.add(Node {
            head,
            arguments: arguments.to_vec(),
            hash,
            depth,
        })
    }

    fn measure(&self, head: Head, arguments: &[TermId]) -> (u64, u32)
        requires head { IsHead head }
        requires arguments { AreBelow (length self.now) arguments.now }
    {
        let (mut hash, mut depth) = (hash_of(head), 0);
        for argument in arguments {
            let node = self.get(*argument);
            hash = mix(hash, node.hash);
            depth = node.depth.saturating_add(1).max(depth);
        }
        (hash, depth)
    }

    /// Terms with the same hash take the keys that follow it, so each term has one number.
    fn find_same(&self, hash: u64, head: Head, arguments: &[TermId]) -> Option<TermId>
        ensures has { IfSome result λ term. term < length self.now }
        ensures means {
            IfSome result
              λ term. (c : Context) → Explains c self.now → Means c term head arguments.now
        }
    {
        let mut key = hash;
        loop {
            let term = self.find(key)?;
            if is_same(self.get(term), head, arguments) {
                return Some(term);
            }
            key = key.wrapping_add(1);
        }
    }

    fn free_key(&self, hash: u64) -> u64 {
        let mut key = hash;
        while self.find(key).is_some() {
            key = key.wrapping_add(1);
        }
        key
    }

    fn add(&mut self, node: Node) -> TermId
        requires head { IsHead node.head }
        requires arguments { AreBelow (length self.old) node.arguments }
        requires count { HasArguments node.head (length node.arguments) }
        ensures term { result ≡ length self.old }
        ensures nodes { self.new ≡ self.old ++ [ node ] }
        ensures in_order { IsInOrder self.old → IsInOrder self.new }
    {
        let term = next_index(self.nodes.len());
        let key = self.free_key(node.hash);
        self.by_hash.insert(key, term);
        self.nodes.push(node);
        term
    }
}

fn is_same(node: &Node, head: Head, arguments: &[TermId]) -> bool
    ensures { IsTrue result → (node.now.head ≡ head) × (node.now.arguments ≡ arguments.now) }
{
    (node.head == head) & (node.arguments.as_slice() == arguments)
}
