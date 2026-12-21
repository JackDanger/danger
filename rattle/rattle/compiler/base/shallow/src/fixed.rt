// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.shallow.specs.Fixed use top_first };
ghost { from Rattle.stack.specs.Stack use Pops };
ghost { from std.Option use get_or as unwrap_or };

use std::marker::Model;

/// A stack of at most `N` items. A contract sees a list, with the top first. Leave the fields alone.
#[derive(Drop)]
pub struct FixedStack<T: Copy, const N: usize> {
    // TODO(hidden-readers): hide these fields, once `is_parametric` can be shown through a hidden reader.
    pub len: usize,
    /// It starts as `None`, since an array needs an initial value.
    pub items: Option<[T; N]>,
    ghost invariant: {
        len ≤ length (unwrap_or items [])
    },
}

impl<T: Copy, const N: usize> Model for FixedStack<T, N> {
    ghost Value = { List T };

    ghost FixedStack = {
        λ len items. top_first len (unwrap_or items [])
    };
}

impl<T: Copy, const N: usize> FixedStack<T, N> {
    #[inline]
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        FixedStack {
            len: 0,
            items: None,
        }
    }

    #[inline]
    pub fn push(&mut self, item: T)
        requires { length self.old < N }
        ensures { self.new ≡ item ∷ self.old }
    {
        let len = self.len;
        self.len = len + 1;
        match &mut self.items {
            Some(items) => items[len] = item,
            None => self.items = Some([item; N]),
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T>
        ensures { Pops self.old result self.new }
    {
        match &self.items {
            Some(items) if self.len > 0 => {
                self.len -= 1;
                Some(items[self.len])
            }
            _ => None,
        }
    }
}
