// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.walk.specs.Preorder use IsFirst, IsRest, IsTaken };
ghost { from RattleLemmas.Options use IsSome, option_to_list };

use std::marker::Model;

/// A [`crate::Preorder`] whose nodes can't be copied.
#[derive(Drop)]
pub struct OwnedPreorder<T> {
    /// The next one is last.
    waiting: Vec<T>,
}

impl<T> Model for OwnedPreorder<T> {
    ghost { from std.List use reverse };

    ghost Value = { List T };

    ghost OwnedPreorder = {
        λ waiting. reverse waiting
    };
}

impl<T: Drop> OwnedPreorder<T> {
    pub fn empty() -> Self
        ensures { result ≡ [] }
    {
        OwnedPreorder {
            waiting: Vec::new(),
        }
    }

    pub fn over(mut roots: Vec<T>) -> Self
        ensures { result ≡ roots }
    {
        roots.reverse();
        OwnedPreorder { waiting: roots }
    }

    #[inline]
    pub fn next(&mut self) -> Option<T>
        ensures items { self.old ≡ option_to_list result ++ self.new }
        ensures variant { IsSome result ↔ (0 < length self.old) }
        // The same, by index.
        ensures first { IsFirst self.old result }
        ensures taken { IsTaken self.old result }
        ensures rest { IsRest self.old self.new }
    {
        self.waiting.pop()
    }

    /// This node comes next.
    #[inline]
    pub fn push(&mut self, node: T)
        ensures { self.new ≡ node ∷ self.old }
    {
        self.waiting.push(node);
    }

    /// These come next, in order.
    pub fn enter(&mut self, mut children: Vec<T>)
    where
        T: Drop,
        ensures { self.new ≡ children ++ self.old }
    {
        while let Some(last) = children.pop() {
            self.push(last);
        }
    }
}
