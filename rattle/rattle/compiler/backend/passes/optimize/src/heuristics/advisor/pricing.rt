// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prices a callee by what its arguments leave of it.

use super::{Advisor, MOST_TOLD};
use crate::finished::Finished;
use crate::heuristics::sites::Site;

/// What a function that a loop leads to pays more for a callee that calls nothing.
const LEAF_SAVES: u32 = 20;

impl<'p, 'l> Advisor<'p, 'l> {
    pub(super) fn is_short_leaf(&mut self, site: &Site, source: &Finished, price: u32) -> bool {
        let anywhere = site.dearest_anywhere(source.summary.hint);
        self.stays
            && !(site.runs_once || site.is_cold)
            && price <= anywhere.saturating_add(LEAF_SAVES)
            && !self.calls_on(site, source)
    }

    /// What the arguments leave of a callee counts if that is cheap enough to be inlined anywhere, or
    /// cheap enough for this call and at most half of the whole.
    pub(super) fn price_at(&mut self, site: &Site, source: &Finished, whole: u32) -> u32 {
        let anywhere = site.dearest_anywhere(source.summary.hint);
        let has_loop = source.summary.loop_depth > 0;
        if (whole <= anywhere && !has_loop) || whole > MOST_TOLD || site.told.is_empty() {
            return whole;
        }
        let most = anywhere.max(site.dearest(source.summary.hint, false).min(whole / 2));
        let runs_often = site.loops > 0 || self.plan.is_in_loop(self.node);
        let Some(scaled) = self.left_at(site, source, whole, most, runs_often) else {
            return whole;
        };
        if scaled <= most { scaled } else { whole }
    }

    /// The code that the arguments leave, with nothing off for the time that they save.
    pub(super) fn kept_at(&mut self, site: &Site, source: &Finished, whole: u32) -> u32 {
        let left = self.left_at(site, source, whole, whole, false);
        whole.min(left.unwrap_or(whole))
    }

    /// The whole also weighs the frame and the number of statements, so this is in proportion to it.
    fn left_at(
        &mut self,
        site: &Site,
        source: &Finished,
        whole: u32,
        most: u32,
        runs_often: bool,
    ) -> Option<u32> {
        let readings = &mut self.readings;
        let left = readings.cost_given(site.callee, source, &site.told, most, runs_often)?;
        Some(left.saturating_mul(whole) / source.summary.cost.max(1))
    }
}
