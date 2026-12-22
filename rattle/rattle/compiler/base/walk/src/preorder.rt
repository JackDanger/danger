// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost {
  from Rattle.walk.specs.Preorder use IsAfter, IsFirst, IsRest, IsTaken, StartsAlike, StartsWith
};
ghost { from RattleLemmas.Lists use zip };
ghost { from RattleLemmas.Options use IsSome, option_to_list };
ghost { from std.List use map };

use base::SmallVec;
use std::marker::Model;

/// Visits each node before its children. Contracts see the nodes that wait, the next one first.
///
/// ```text
/// let mut walk = Preorder::new(root);
/// while let Some(node) = walk.next() {
///     walk.enter(children(node)); // or leave this out, to skip them
/// }
/// ```
#[derive(Drop)]
pub struct Preorder<T: Copy> {
    /// The next node is kept apart, so that a chain of only children never touches `rest`.
    first: Option<T>,
    rest: SmallVec<T>,
    // With a ghost field here, a walk that holds this keeps its invariant in its name.
    // TODO(read-maps): remove this, once `SmallVec` has that law.
    ghost is_kept: { ⊤ },
}

impl<T: Copy> Model for Preorder<T> {
    ghost { from RattleLemmas.Options use option_to_list };
    ghost { from std.List use reverse };

    ghost Value = { List T };

    ghost Preorder = {
        λ first rest. option_to_list first ++ reverse rest
    };
}

impl<T: Copy> Preorder<T> {
    #[inline(always)]
    pub fn new(root: T) -> Self
        ensures { result ≡ [ root ] }
    {
        Preorder {
            first: Some(root),
            rest: SmallVec::new(),
        }
    }

    #[inline(always)]
    pub fn empty() -> Self
        ensures { result ≡ [] }
    {
        Preorder {
            first: None,
            rest: SmallVec::new(),
        }
    }

    #[inline(always)]
    pub fn over(roots: &[T]) -> Self
        ensures { result ≡ roots.now }
    {
        let mut walk = Preorder::empty();
        walk.enter(roots);
        walk
    }

    #[inline(always)]
    pub fn next(&mut self) -> Option<T>
        ensures items { self.old ≡ option_to_list result ++ self.new }
        ensures variant { IsSome result ↔ (0 < length self.old) }
        // The same, by index.
        ensures first { IsFirst self.old result }
        ensures taken { IsTaken self.old result }
        ensures rest { IsRest self.old self.new }
    {
        match self.first.take() {
            Some(node) => Some(node),
            None => self.rest.pop(),
        }
    }

    /// This node comes next.
    #[inline(always)]
    pub fn push(&mut self, node: T)
        ensures { self.new ≡ node ∷ self.old }
    {
        if let Some(second) = self.first.replace(node) {
            self.rest.push(second);
        }
    }

    /// These come next, in order.
    #[inline]
    pub fn enter(&mut self, children: &[T])
        ensures { self.new ≡ children.now ++ self.old }
    {
        let mut left = children;
        while let Some((last, front)) = left.split_last() {
            self.push(*last);
            left = front;
        }
    }
}

impl<A: Copy, B: Copy> Preorder<(A, B)> {
    /// For a walk over two trees at once. It stops at the end of the shorter list.
    #[inline]
    pub fn enter_pairs(&mut self, left: &[A], right: &[B])
        ensures items { self.new ≡ zip left.now right.now ++ self.old }
        ensures left {
            StartsWith (λ it. it.0) (min (length left.now) (length right.now)) self.new left.now
        }
        ensures right {
            StartsWith (λ it. it.1) (min (length left.now) (length right.now)) self.new right.now
        }
        ensures rest { IsAfter self.old (min (length left.now) (length right.now)) self.new }
    {
        let mut index = left.len().min(right.len());
        while index > 0 {
            index -= 1;
            self.push((left[index], right[index]));
        }
    }

    /// For a walk in which a node hands something down, such as its depth.
    #[inline]
    pub fn enter_with(&mut self, children: &[A], context: B)
        ensures items { self.new ≡ map (λ child. (child, context)) children.now ++ self.old }
        ensures children { StartsWith (λ it. it.0) (length children.now) self.new children.now }
        ensures context { StartsAlike (λ it. it.1) (length children.now) self.new context }
        ensures rest { IsAfter self.old (length children.now) self.new }
    {
        let mut left = children;
        while let Some((last, front)) = left.split_last() {
            self.push((*last, context));
            left = front;
        }
    }
}

impl<'a, N> Preorder<&'a N> {
    /// For a tree that owns its children.
    #[inline]
    pub fn enter_refs(&mut self, children: &'a [N])
        ensures items { map (λ it. it.now) self.new ≡ children.now ++ map (λ it. it.now) self.old }
        ensures children { StartsWith (λ it. it.now) (length children.now) self.new children.now }
        ensures rest { IsAfter self.old (length children.now) self.new }
    {
        let mut left = children;
        while let Some((last, front)) = left.split_last() {
            self.push(last);
            left = front;
        }
    }
}
