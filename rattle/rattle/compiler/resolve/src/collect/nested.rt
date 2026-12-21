// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Visiting items in written order, with those inside the ones that are entered.

use syntax::ItemIn;

#[derive(Drop)]
pub(crate) struct Nested<'s, C: Drop> {
    /// What is left of the innermost list, last first.
    rest: Vec<ItemIn<'s>>,
    context: C,
    outer: Vec<(Vec<ItemIn<'s>>, C)>,
}

impl<'s, C: Drop> Nested<'s, C> {
    pub(crate) fn new(mut rest: Vec<ItemIn<'s>>, context: C) -> Self {
        rest.reverse();
        Nested {
            rest,
            context,
            outer: Vec::new(),
        }
    }

    pub(crate) fn context(&self) -> &C {
        &self.context
    }

    pub(crate) fn enter(&mut self, mut items: Vec<ItemIn<'s>>, context: C) {
        items.reverse();
        let rest = std::mem::replace(&mut self.rest, items);
        self.outer
            .push((rest, std::mem::replace(&mut self.context, context)));
    }

    pub(crate) fn next(&mut self) -> Option<ItemIn<'s>> {
        while self.rest.is_empty() {
            self.leave()?;
        }
        self.rest.pop()
    }

    fn leave(&mut self) -> Option<()> {
        let (rest, context) = self.outer.pop()?;
        self.rest = rest;
        self.context = context;
        Some(())
    }
}
