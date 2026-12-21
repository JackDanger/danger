// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The binders around a term, in which a variable is found with no search.

use crate::terms::expr::Binder;
use base::{ItemId, ItemIndex};

#[derive(Drop)]
pub(super) struct InScope<'a> {
    /// The outermost is first. Each has the position of the one that it hides.
    all: Vec<(Binder<'a>, Option<usize>)>,
    innermost: ItemIndex,
}

fn key_of(binder: Binder<'_>) -> ItemId {
    ItemId::from_bits((binder.name.number() as u64) << 32 | binder.number as u64)
}

impl<'a> InScope<'a> {
    pub(super) fn new() -> Self {
        InScope {
            all: Vec::new(),
            innermost: ItemIndex::new(),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.all.len()
    }

    pub(super) fn push(&mut self, binder: Binder<'a>) {
        let hidden = self.position(binder);
        self.innermost.insert(key_of(binder), self.all.len());
        self.all.push((binder, hidden));
    }

    pub(super) fn pop(&mut self) {
        match self.all.pop() {
            Some((binder, Some(hidden))) => self.innermost.insert(key_of(binder), hidden),
            Some((binder, None)) => {
                self.innermost.remove(key_of(binder));
            }
            None => {}
        }
    }

    pub(super) fn truncate(&mut self, len: usize) {
        for _ in len..self.all.len() {
            self.pop();
        }
    }

    /// Of the innermost one.
    pub(super) fn position(&self, binder: Binder<'a>) -> Option<usize> {
        self.innermost.get(key_of(binder))
    }

    pub(super) fn is_bound_once(&self, binder: Binder<'a>) -> bool {
        let found = self.position(binder).and_then(|it| self.all.get(it));
        matches!(found, Some((_, None)))
    }
}
