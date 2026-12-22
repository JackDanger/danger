// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a bound that leads back to itself.

/// The nodes that lead to the current one of a depth-first walk, each with its depth.
#[derive(Drop)]
pub(crate) struct Ancestors<T>(Vec<(usize, T)>);

impl<T: PartialEq + Drop> Ancestors<T> {
    pub(crate) fn new() -> Self {
        Ancestors(Vec::new())
    }

    /// Moves to a node, which is one deeper than its parent, and says whether it equals one that leads to it.
    pub(crate) fn repeats(&mut self, depth: usize, node: T) -> bool {
        self.0.retain(|it| it.0 < depth);
        let repeats = self.0.iter().any(|it| it.1 == node);
        self.0.push((depth, node));
        repeats
    }

    /// It counts the current node.
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }
}
