// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The errors so far.

ghost { from Rattle.typeck.specs.Ids use HasError };
ghost { from RattleLemmas.Quantifiers use All };

use super::Context;
use crate::Error;
use base::{Diagnostics, Span};

impl Context<'_> {
    #[inline]
    pub(crate) fn has_reported(&self) -> bool {
        !self.errors.is_empty()
    }

    pub(crate) fn error_count(&self) -> usize {
        self.errors.as_slice().len()
    }

    /// Whether any error after the first `count` is of an associated type that a `dyn` doesn't give.
    pub(crate) fn lacks_projection_since(&self, count: usize) -> bool {
        let errors = self.errors.as_slice();
        for index in count..errors.len() {
            if matches!(
                errors[index].1,
                Error::Unsupported(crate::Feature::ProjectionThroughDyn)
            ) {
                return true;
            }
        }
        false
    }

    pub(crate) fn report(&mut self, span: Span, error: Error)
        requires { HasError self.old error }
        ensures { self.new ≡ self.old }
    {
        self.errors.report(span, error);
    }

    /// For a fact that should always hold, but isn't proved. The body then ends with
    /// [`Error::Internal`], so the caller can go on with any value.
    #[cold]
    pub(crate) fn note_flaw(&self) {
        self.inference.note_flaw();
    }

    pub(crate) fn take_flaw(&self) -> bool {
        self.inference.take_flaw()
    }

    /// For a search that stops at a limit. The body is then refused, so the caller can go on with
    /// any answer.
    #[cold]
    pub(crate) fn give_up(&self) {
        self.inference.give_up();
    }

    pub(crate) fn limit_reached(&self) -> Option<limits::Limit> {
        self.inference.limit_reached()
    }

    pub(crate) fn take_errors(&mut self) -> Diagnostics<Error>
        ensures { (self.new ≡ self.old) × All (λ it. HasError self.old it.1) result }
    {
        std::mem::replace(&mut self.errors, Diagnostics::new())
    }
}
