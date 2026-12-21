// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms that wait for a part to be checked.

ghost { from Rattle.typeck.specs.Forms use HasWaiting };
ghost { from Rattle.typeck.specs.Patterns use HasWaitingPattern };
ghost { from RattleLemmas.Options use IfSome };

use super::Context;
use crate::checker::{Waiting, WaitingPattern};

impl<'src> Context<'src> {
    #[inline(always)]
    pub(crate) fn push_waiting(&mut self, item: Waiting<'src>)
        requires { HasWaiting self.old item }
        ensures { self.new ≡ self.old }
    {
        self.kept.waiting.truncate(self.kept.waiting_count);
        self.kept.waiting.push(item);
        self.kept.waiting_count = self.kept.waiting.len();
    }

    #[inline]
    pub(crate) fn innermost_waiting(&self) -> Option<&Waiting<'src>>
        ensures { IfSome result (λ it. HasWaiting self.now it.now) }
    {
        self.kept
            .waiting
            .get(self.kept.waiting_count.checked_sub(1)?)
    }

    pub(crate) fn waiting_at(&self, depth: usize) -> Option<&Waiting<'src>> {
        let innermost = self.kept.waiting_count.checked_sub(1)?;
        self.kept.waiting.get(innermost.checked_sub(depth)?)
    }

    /// Nothing waits for the outermost expression, and then this pops nothing.
    #[inline]
    pub(crate) fn pop_waiting(&mut self)
        ensures { self.new ≡ self.old }
    {
        self.kept.waiting.truncate(self.kept.waiting_count);
        self.kept.waiting_count = self.kept.waiting_count.saturating_sub(1);
    }

    /// The form that was just popped, if any. It stays until the next push or pop, so it needn't
    /// be copied.
    #[inline]
    pub(crate) fn popped_waiting(&self) -> Option<&Waiting<'src>>
        ensures { IfSome result (λ it. HasWaiting self.now it.now) }
    {
        self.kept.waiting.get(self.kept.waiting_count)
    }

    #[inline(always)]
    pub(crate) fn push_waiting_pattern(&mut self, item: WaitingPattern<'src>)
        requires { HasWaitingPattern self.old item }
        ensures { self.new ≡ self.old }
    {
        self.kept.waiting_patterns.push(item);
    }

    #[inline]
    pub(crate) fn pop_waiting_pattern(&mut self) -> Option<WaitingPattern<'src>>
        ensures { (self.new ≡ self.old) × IfSome result (HasWaitingPattern self.new) }
    {
        self.kept.waiting_patterns.pop()
    }
}
