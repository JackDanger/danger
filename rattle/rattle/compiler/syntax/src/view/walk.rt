// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walks lists that are nested in one another, such as the items of modules.

use crate::view::{HasRole, List, View};

/// A list, how far the walk has come in it, and what the caller knows of it.
#[keyed_by(HasRole)]
struct Level<'a, T: HasRole, C> {
    list: List<'a, T>,
    next: usize,
    context: C,
}

/// A derive would bound every parameter.
impl<'a, T: HasRole, C: Drop> Drop for Level<'a, T, C> {
    fn drop(&mut self);
}

/// Gives the elements in source order. The caller says which lists to enter, and gives each a
/// context, such as the module that its items are in.
#[keyed_by(HasRole)]
pub struct Walk<'a, T: HasRole, C> {
    innermost: Level<'a, T, C>,
    outer: Vec<Level<'a, T, C>>,
}

/// A derive would bound every parameter.
impl<'a, T: HasRole, C: Drop> Drop for Walk<'a, T, C> {
    fn drop(&mut self);
}

impl<'a, T: View<'a>, C: Drop> Walk<'a, T, C> {
    pub fn new(list: List<'a, T>, context: C) -> Self {
        Walk {
            innermost: Level {
                list,
                next: 0,
                context,
            },
            outer: Vec::new(),
        }
    }

    pub fn next(&mut self) -> Option<T> {
        while self.innermost.next >= self.innermost.list.len() {
            self.innermost = self.outer.pop()?;
        }
        let element = self.innermost.list.element(self.innermost.next);
        self.innermost.next += 1;
        Some(element)
    }

    /// The context of the list that the walk is in.
    pub fn context(&self) -> &C {
        &self.innermost.context
    }

    /// The elements of `list` come next, and then the walk goes on where it was.
    pub fn enter(&mut self, list: List<'a, T>, context: C) {
        let inner = Level {
            list,
            next: 0,
            context,
        };
        self.outer
            .push(std::mem::replace(&mut self.innermost, inner));
    }
}
