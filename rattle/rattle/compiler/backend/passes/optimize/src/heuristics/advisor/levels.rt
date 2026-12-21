// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps a callee's storage out of the frames of a recursion.

use super::{Advisor, LEAN_COST};
use crate::finished::Finished;
use crate::heuristics::sites::Site;

/// Storage that counts in the frame of a function that recurses.
const BULKY_BYTES: u64 = 48;

/// Storage that counts in the frame of one that may recurse by calls that aren't known.
const BUFFER_BYTES: u64 = 1024;

/// Storage that a recursion leaves to a callee that returns before the next level.
const ARRAY_BYTES: u64 = 128;

impl<'p, 'l> Advisor<'p, 'l> {
    /// Each level would hold a buffer that only the call needs.
    pub(super) fn widens_levels(&self, site: &Site, source: &Finished) -> bool {
        let summary = source.summary;
        let is_wide = summary.buffer_bytes.min(summary.storage_bytes) >= ARRAY_BYTES;
        if site.loops > 0 || !is_wide || summary.hint.is_always() {
            return false;
        }
        let Some(callee) = self.plan.find(site.callee) else {
            return false;
        };
        self.plan.recurses_past(self.node, callee)
    }

    /// A slow way, such as one that formats a message, would add its storage to each level's frame.
    pub(super) fn deepens_recursion(&mut self, site: &Site, source: &Finished, price: u32) -> bool {
        let summary = source.summary;
        let is_aside = site.loops == 0 && (site.is_late || site.is_parting || site.is_cold);
        let is_bulky = summary.storage_bytes >= BULKY_BYTES && price > LEAN_COST;
        if is_aside
            && summary.storage_bytes >= BUFFER_BYTES
            && !summary.hint.is_always()
            && self.plan.may_recurse(self.node)
        {
            return true;
        }
        is_aside
            && is_bulky
            && summary.loop_depth == 0
            && !summary.hint.is_always()
            && self.plan.shares_recursion(self.node)
            && self.calls_on(site, source)
    }
}
