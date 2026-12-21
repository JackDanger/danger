// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What differs for a function that is optimized again, once all have results.

use super::{Advisor, Offer, holds_buffer};
use crate::finished::Finished;
use crate::heuristics::cost::cost_of;
use crate::heuristics::sites::Site;
use crate::heuristics::{NodeId, Plan};
use mir::Body;

/// What a function that has been optimized may still add.
const FUEL_AGAIN: u32 = 500;

/// Enough to inline, clean up, and move what was lent into locals.
const PASSES_AGAIN: u32 = 6;

/// What it may add for a callee that makes calls, and that the first run could have inlined.
const ADDED_AGAIN: u32 = 25;

/// A function that costs more takes no more passes than those.
const MOST_FINISHED: u32 = 1000;

/// How much of a function's cost each call that it inlines pays for.
const COST_PER_CALL: u32 = 1500;

impl<'p, 'l> Advisor<'p, 'l> {
    /// For the calls in the loops of a function that has been optimized.
    pub fn again(
        plan: &'p Plan<'l>,
        finished: &'p [Option<&'p Finished>],
        node: NodeId,
        callers: &'p [u32],
    ) -> Self
        requires node { node < length plan.now.choices }
        requires finished { length finished.now ≡ length plan.now.choices }
    {
        let mut advisor = Advisor::new(plan, finished, node);
        advisor.callers = callers;
        advisor.inlining_fuel = FUEL_AGAIN;
        if matches!(finished.get(node as usize), Some(Some(it)) if it.summary.cost <= MOST_FINISHED)
        {
            advisor.passes_held = advisor.passes.saturating_sub(PASSES_AGAIN);
        }
        advisor.passes = advisor.passes.min(PASSES_AGAIN);
        advisor
    }

    /// The new locals are worth a whole run.
    pub fn note_promoted(&mut self, has_promoted: bool) {
        if has_promoted {
            self.passes = self.passes.saturating_add(self.passes_held);
            self.passes_held = 0;
        }
    }

    /// The passes go over the whole function again.
    pub(super) fn is_worth_run(&self, offers: &[Offer], own: u32) -> bool {
        if !self.is_again() {
            return true;
        }
        let mut paid = 0u32;
        for offer in offers {
            if offer.is_taken {
                paid = paid.saturating_add(COST_PER_CALL);
            }
        }
        own <= paid
    }

    pub(super) fn is_again(&self) -> bool {
        !self.callers.is_empty()
    }

    /// The first run has measured its result.
    pub(super) fn own_cost(&self, body: Body<'_>) -> u32 {
        match self.finished.get(self.node as usize) {
            Some(Some(own)) if self.is_again() => own.summary.cost,
            _ => cost_of(body),
        }
    }

    pub(super) fn size_of(&self, source: &Finished) -> Option<u32> {
        if self.is_again() {
            source.summary.last_size
        } else {
            source.summary.size
        }
    }

    pub(super) fn calls_of(&self, callee: NodeId) -> u32
        requires { callee < length self.now.plan.now.choices }
    {
        let planned = self.plan.calls_of(callee);
        match self.callers.get(callee as usize) {
            Some(left) if planned < u32::MAX => *left,
            _ => planned,
        }
    }

    /// A copy of a shared callee has to run on each turn, and mustn't be a slow way that was left.
    pub(super) fn stays_again(&mut self, site: &Site, source: &Finished, price: u32) -> bool {
        let Some(callee) = self.plan.find(site.callee) else {
            return true;
        };
        if holds_buffer(source) && self.plan.shares_recursion(self.node) {
            return true;
        }
        if self.calls_of(callee) == 1 || source.summary.hint.is_always() || price <= site.cost {
            return false;
        }
        // Its one caller left it, and has since been copied.
        let was_only = self.plan.is_called_once(callee) && source.summary.last_size == Some(price);
        let is_dear = price > site.cost.saturating_add(ADDED_AGAIN);
        let was_left = source.summary.size.is_some() && !site.lends_touched && is_dear;
        !site.runs_each_turn()
            || (was_left && was_only)
            || (was_left && !self.plan.shares_recursion(self.node) && self.calls_on(site, source))
    }
}
