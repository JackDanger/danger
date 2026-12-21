// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds where a part of an expanded item is in the item as it was written.

use super::Origins;
use crate::trace::{self, Traced};
use base::Span;
use syntax::Input;

impl Origins {
    /// Anything that a macro wrote is placed at the outermost call.
    pub fn place(&self, span: Span) -> Span {
        let (first, last) = self.place_ends(span);
        trace::from_to(first.start(), trace::end_of(last))
    }

    /// Like `place`, but it looks into the calls.
    pub fn trace(&self, expansion: Input<'_>, span: Span) -> Traced {
        if self.is_from_one_call(span)
            && let Some(traced) = self.traces.find(expansion, span)
        {
            return traced;
        }
        Traced::only(self.place(span))
    }

    /// For a call that is left in the expansion, the innermost call in the item that led to it.
    pub fn trace_call(&self, expansion: Input<'_>, call: Span) -> Span {
        if self.is_from_one_call(call)
            && let Some(traced) = self.traces.find_call(expansion, call)
        {
            return traced.in_item;
        }
        self.place(call)
    }

    fn is_from_one_call(&self, span: Span) -> bool {
        let (first, last) = self.place_ends(span);
        first == last && matches!(self.last_call_at(span.start()), Some(it) if it.0 == first)
    }

    fn place_ends(&self, span: Span) -> (Span, Span) {
        let len = span.len().min(1);
        let last = trace::end_of(span).saturating_sub(len);
        (self.place_at(span.start(), len), self.place_at(last, len))
    }

    fn place_at(&self, position: u32, len: u32) -> Span {
        let Some((call, _, end)) = self.last_call_at(position) else {
            return Span::new(position, len);
        };
        if end <= position {
            Span::new(trace::end_of(call).saturating_add(position - end), len)
        } else {
            call
        }
    }

    /// The last whose expansion starts here or earlier.
    fn last_call_at(&self, position: u32) -> Option<(Span, u32, u32)> {
        let count = self.calls.partition_point(|it| it.1 <= position);
        self.calls.get(count.checked_sub(1)?).copied()
    }
}
