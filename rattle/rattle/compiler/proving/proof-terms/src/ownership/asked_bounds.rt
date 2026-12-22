// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An index's bound is a goal only once on a path, however often a statement reaches its element.

use crate::builder::Builder;
use crate::terms::expr::{Expr, Node};

impl<'a> Builder<'a> {
    /// The author's answer, if a goal on the way here had this claim.
    pub(crate) fn earlier_answer(&self, claim: Expr<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        for goal in &self.asked.goals {
            if let Node::Pi(_, _, asked) = x.node(goal.claim)
                && asked == claim
                && let Some(record) = &goal.known
                && self.state.knows(record)
            {
                let answer = x.project(x.the("needs"), goal.binder.name);
                return Some(x.apply(answer, &[self.witness(record)]));
            }
        }
        None
    }
}
