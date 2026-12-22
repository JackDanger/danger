// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses a call by its odds of being hot.

use super::Advisor;
use crate::finished::Finished;
use crate::heuristics::odds::{Setting, statements, worth};
use crate::heuristics::sites::Site;

impl<'p, 'l> Advisor<'p, 'l> {
    /// It seems to run too seldom for what it adds.
    pub(super) fn is_unlikely(&mut self, site: &Site, source: &Finished, price: u32) -> bool {
        // An interpreter's loop has many such calls, each in a rare arm, and together they are hot.
        // One outside the loop, such as a drop, would keep the loop's variable in memory.
        if ((site.loops > 0 && site.lends) || site.lends_to_loop) && !self.is_again() {
            return false;
        }
        let setting = Setting {
            functions: self.plan.node_count(),
            calls_of_caller: self.calls_of(self.node),
            callee: source.summary,
            callee_calls: self.calls_on(site, source),
            is_again: self.is_again(),
        };
        let most = statements(worth(site, setting)).max(self.plan.budget().tiny_size);
        price.saturating_sub(site.cost) > most
    }
}
