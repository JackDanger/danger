// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Polling an `async fn`'s future after it was ready. That panics, whatever its clauses say.

use crate::builder::Builder;
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    /// Whether this is a `poll` that may do more than its function's clauses allow.
    pub(super) fn excuses_late_polls(&self) -> bool {
        self.is_async() && self.has_the_body() && !self.may_always_panic()
    }

    /// What a poll of this future may do, if the clauses allow `allowed`.
    pub(super) fn poll_allows(&self, future: Expr<'a>, allowed: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        if self.excuses_late_polls() {
            x.call("or_late", &[x.field(future, "is_finished"), allowed])
        } else {
            allowed
        }
    }

    /// That a late poll may panic.
    pub(super) fn late_panic(&self) -> Expr<'a> {
        let x = self.exprs;
        let allowed = if self.excuses_late_polls() {
            x.call("as_late", &[x.the("is_over")])
        } else {
            x.unit()
        };
        x.function(&["ends", "is_over"], allowed)
    }

    /// That this function may pass on a callee's panic, from a proof that its clauses allow that.
    pub(crate) fn passed_panic(&self, allows: Expr<'a>) -> Expr<'a> {
        if self.excuses_late_polls() {
            self.exprs.call("by_clauses", &[allows])
        } else {
            allows
        }
    }
}
