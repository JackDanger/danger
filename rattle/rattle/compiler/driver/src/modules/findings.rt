// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check of a file's syntax finds. The parser skips each item in a function's body, so the
//! check has to parse that item on its own, and then the items that are nested in it.

use crate::error::Error;
use base::Span;
use syntax::TokenBuf;

#[derive(Drop)]
pub enum Finding {
    Error(Span, Error),
    /// An item in a body, which is yet to be checked.
    Item(Span, TokenBuf),
    /// Something has a syntax error, which is left to the pass that reads it.
    Unread,
}

/// Gives findings in order. Those of a nested item come where the item was.
#[derive(Drop)]
pub struct Findings {
    /// In reverse order.
    pending: Vec<Finding>,
}

impl Findings {
    pub fn new(mut found: Vec<Finding>) -> Self {
        found.reverse();
        Findings { pending: found }
    }

    pub fn next(&mut self) -> Option<Finding> {
        self.pending.pop()
    }

    /// Puts `found` before all that is pending.
    pub fn enter(&mut self, mut found: Vec<Finding>) {
        found.reverse();
        self.pending.append(&mut found);
    }
}

pub fn shifted(origin: u32, span: Span) -> Span {
    Span::new(origin.saturating_add(span.start()), span.len())
}
