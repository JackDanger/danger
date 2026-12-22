// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stack that holds the parser's tasks.

ghost { from RattleLemmas.Options use IsSome, option_to_list };

use std::marker::Model;

/// A contract sees a list, with the top first.
#[derive(Drop)]
pub(crate) struct Pending<T> {
    items: Vec<T>,
}

impl<T> Model for Pending<T> {
    ghost { from std.List use reverse };

    ghost Value = { List T };

    ghost Pending = {
        λ items. reverse items
    };
}

impl<T: Drop> Pending<T> {
    pub(crate) fn new() -> Self
        ensures { result ≡ [] }
    {
        Pending { items: Vec::new() }
    }

    #[inline(always)]
    pub(crate) fn push(&mut self, item: T)
        ensures { self.new ≡ item ∷ self.old }
    {
        self.items.push(item);
    }

    #[inline(always)]
    pub(crate) fn pop(&mut self) -> Option<T>
        ensures items { self.old ≡ option_to_list result ++ self.new }
        ensures variant { IsSome result ↔ (0 < length self.old) }
    {
        self.items.pop()
    }
}

impl<T: Copy> Pending<T> {
    /// Empties the stack, but keeps its memory.
    pub(crate) fn emptied(mut self) -> Self
        ensures { result ≡ [] }
    {
        self.items.clear();
        self.items.reserve(limits::USUAL_TASKS);
        self
    }

    #[inline(always)]
    pub(crate) fn push_all(&mut self, items: &[T])
        ensures { self.new ≡ items.now ++ self.old }
    {
        let mut left = items;
        while let Some((last, front)) = left.split_last() {
            self.push(*last);
            left = front;
        }
    }
}
