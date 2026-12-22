// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that is given a lock's guard can't pay its debt. This finds that call, for the goal's text.

use crate::builder::Builder;
use crate::handles::{Point, Statement};

impl<'a> Builder<'a> {
    /// If the goal says that a lock has no level, the first call that gets its guard and doesn't release it.
    pub(crate) fn call_given_guard(&self, goal: &str) -> Option<Point<'a>> {
        let (lock, _) = goal.split_once("-owes_nothing")?;

        // Keeping the guard wouldn't help in these.
        if self.does_io() || self.is_async() {
            return None;
        }

        let mut holders = Vec::new();
        for step in self.derivation.steps() {
            let (statement, mut is_moved) = (self.function.statement(step.point()), false);
            for it in &self.moves_in(statement) {
                if holders.contains(&it.from) {
                    holders.push(it.to);
                    is_moved = true;
                }
            }

            if let Statement::Call(result, _, _) = statement
                && let Some(callee) = self.callee_summary(step)
            {
                if is_moved && !callee.releases() && !callee.binds_account() {
                    return Some(step.point());
                }
                if callee.acquires && step.name().unwrap_or("") == lock {
                    holders.push(result);
                }
            }
        }
        None
    }
}
