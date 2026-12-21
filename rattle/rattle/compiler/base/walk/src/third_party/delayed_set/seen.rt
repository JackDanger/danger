// Modified by Anthropic, 2026-12-14

//! Adapted from rustc's delayed set.

use limits::UNREMEMBERED_NODES;
use std::collections::HashSet;
use std::hash::Hash;

/// Lets a walk enter a shared node once, and not once for each way to it. A short walk stores
/// nothing, so this suits a search that may meet a node twice without harm.
#[derive(Drop)]
#[keyed_by(Eq, Hash)]
pub struct Seen<T: Copy + Eq + Hash> {
    met: u32,
    nodes: Option<Box<HashSet<T>>>,
}

impl<T: Copy + Eq + Hash> Seen<T> {
    #[inline(always)]
    pub fn new() -> Self {
        Seen {
            met: 0,
            nodes: None,
        }
    }

    /// False only if it was asked about this node before.
    #[inline]
    pub fn is_new(&mut self, node: T) -> bool {
        if self.met < UNREMEMBERED_NODES {
            self.met += 1;
            return true;
        }
        self.remember(node)
    }

    #[cold]
    #[inline(never)]
    fn remember(&mut self, node: T) -> bool {
        self.nodes
            .get_or_insert_with(|| Box::new(HashSet::new()))
            .insert(node)
    }
}
