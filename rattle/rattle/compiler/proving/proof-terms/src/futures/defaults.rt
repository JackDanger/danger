// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A written `impl Future` that keeps its trait's defaults, and so promises nothing.

use super::awaits::polled;
use crate::builder::Builder;
use crate::items::Callable;
use crate::terms::expr::Expr;
use types::LangItem;

impl<'a> Builder<'a> {
    /// In its `poll` or `finish`, a proof of the `ensures`.
    pub(crate) fn ensured_by_any_future(&self) -> Option<Expr<'a>> {
        let x = self.exprs;
        if self.is_default_future(self.own, "poll", "reaches")
            && self.keeps_default(self.own, "suspends")
        {
            let last = x.field(self.state.parameters.first()?.original.decoded, "new");
            Some(polled(
                x,
                x.function(&["start", "reached"], x.unit()),
                x.pair(last, x.unit()),
            ))
        } else if self.is_default_future(self.own, "finish", "finished") {
            Some(x.unit())
        } else {
            None
        }
    }

    /// Whether it is this method of an `impl Future` that leaves that member to the trait.
    fn is_default_future(&self, method: Callable<'a>, name: &str, member: &str) -> bool {
        matches!(method.implemented(), Some(of) if of.item().lang() == Some(LangItem::Future))
            && method.item().name() == name
            && self.keeps_default(method, member)
    }
}
