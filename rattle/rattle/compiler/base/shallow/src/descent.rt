// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.shallow.specs.Descent use Fits, work };
ghost { from Rattle.stack.specs.Stack use Pops };
ghost { from RattleLemmas.Options use IfSome };

use crate::FixedStack;

/// Gives the nodes of a tree, each before its children, with how much deeper the walk may go.
/// A loop over it has `work` as its measure.
#[derive(Drop)]
pub struct Descent<T: Copy, const N: usize> {
    pending: FixedStack<(T, u32), N>,
    /// The depth of the last node, until it is entered.
    depth: u32,

    ghost fits: { Fits N pending depth },
}

impl<T: Copy, const N: usize> Descent<T, N> {
    #[inline]
    pub fn new(root: T, depth: u32) -> Self
        requires { depth < N }
        ensures { result.pending ≡ [ (root, depth) ] }
    {
        let mut pending = FixedStack::new();
        pending.push((root, depth));
        Descent { pending, depth: 0 }
    }

    #[inline]
    pub fn next(&mut self) -> Option<(T, u32)>
        ensures steps { Pops self.old.pending result self.new.pending }
        ensures depth { IfSome result λ it. self.new.depth ≡ it.1 }
        ensures shrinks {
            IfSome result
              λ _. work self.new.pending self.new.depth < work self.old.pending self.old.depth
        }
    {
        let (node, depth) = self.pending.pop()?;
        self.depth = depth;
        Some((node, depth))
    }

    /// The last node's only child comes next.
    #[inline]
    pub fn enter(&mut self, child: T)
        requires { 0 < self.old.depth }
        ensures steps { self.new.pending ≡ (child, self.old.depth - 1) ∷ self.old.pending }
        ensures shrinks {
            work self.new.pending self.new.depth ≤ work self.old.pending self.old.depth
        }
    {
        self.pending.push((child, self.depth - 1));
        self.depth = 0;
    }

    /// The last node's two children come next, in this order.
    #[inline]
    pub fn enter_both(&mut self, first: T, second: T)
        requires { 0 < self.old.depth }
        ensures steps {
            self.new.pending ≡ (first, self.old.depth - 1)
              ∷ (second, self.old.depth - 1)
              ∷ self.old.pending
        }
        ensures shrinks {
            work self.new.pending self.new.depth ≤ work self.old.pending self.old.depth
        }
    {
        self.pending.push((second, self.depth - 1));
        self.pending.push((first, self.depth - 1));
        self.depth = 0;
    }
}
