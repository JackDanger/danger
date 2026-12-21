// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.stack.specs.Stack use Pops };
ghost { from RattleLemmas.Tests use IsTrue };

use limits::USUAL_FRAMES;
use std::marker::Model;

/// A contract sees a list, with the top first.
#[derive(Drop)]
pub struct Stack<T> {
    /// The bottom, so that a stack of one doesn't allocate.
    first: Option<T>,
    items: Vec<T>,
}

impl<T> Model for Stack<T> {
    ghost { from Rattle.stack.specs.Stack use contents };

    ghost Value = { List T };

    ghost Stack = {
        λ first items. contents first items
    };
}

impl<T: Drop> Stack<T> {
    #[inline]
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        Stack {
            first: None,
            items: Vec::new(),
        }
    }

    #[inline]
    pub fn push(&mut self, item: T)
        ensures { self.new ≡ item ∷ self.old }
    {
        if self.items.is_empty() {
            if self.first.is_none() {
                std::mem::forget(self.first.replace(item));
                return;
            }
            self.items.reserve(USUAL_FRAMES);
        }
        self.items.push(item);
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T>
        ensures { Pops self.old result self.new }
    {
        match self.items.pop() {
            Some(it) => Some(it),
            None => self.first.take(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool
        ensures { IsTrue result ↔ (self.now ≡ []) }
    {
        self.items.is_empty() && self.first.is_none()
    }

    #[inline]
    pub(crate) fn destroy_empty(self)
        requires { self ≡ [] }
    {
        let Stack { first, items } = self;
        std::mem::forget(first);
        // The test keeps this safe in a build that has no contracts.
        if items.is_empty() {
            items.destroy_empty();
        } else {
            std::mem::forget(items);
        }
    }
}
