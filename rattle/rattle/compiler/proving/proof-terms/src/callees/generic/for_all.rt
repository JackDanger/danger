// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of an impl's needs a generic member is given.

use super::Given;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::higher_ranked::Ranked;
use crate::callees::relaxed::Span;
use crate::callees::showing::Goal;
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    /// The goal for one of a family's impl's needs, which takes this many lifetimes.
    pub(super) fn entailment(
        &self,
        need: &Need<'a>,
        ranked: Option<Ranked<'a>>,
        taken: u32,
        span: Span<'a>,
        given: &Given<'a>,
    ) -> Result<Goal<'a>, Unsupported> {
        let is_plain = ranked.is_none() && taken == 0 || self.is_among_given(need, given);
        if !is_plain && matches!(need, Need::Method(witness, _) if !self.is_assumed(witness)) {
            return self.unsupported("a generic associated type whose impl needs a `for<'a>` bound");
        }
        Ok(Goal::Entailed(need.clone(), span, given.clone()))
    }

    fn is_among_given(&self, need: &Need<'a>, given: &Given<'a>) -> bool {
        for (other, _) in given.needs.iter() {
            if self.is_same_need(need, other) {
                return true;
            }
        }
        false
    }

    /// Those of a generic method's own needs that its trait's bound states for all lifetimes.
    fn given_for_all(
        &self,
        declared: &Called<'a>,
        given: &[(Need<'a>, Span<'a>)],
    ) -> Result<Vec<Need<'a>>, Unsupported> {
        let (all, mut found) = (self.lifetimes_taken(declared.function)?, Vec::new());
        for ((need, _), taken) in given.iter().zip(self.only_own(declared, all)?) {
            if taken > 0
                && matches!(
                    need,
                    Need::Part(..) | Need::ErasedPart(..) | Need::Constant(..) | Need::Method(..)
                )
            {
                found.push(need.clone());
            }
        }
        Ok(found)
    }

    /// A call shows what it gives at one lifetime only.
    pub(super) fn check_can_give(
        &self,
        called: &Called<'a>,
        given: &[(Need<'a>, Span<'a>)],
    ) -> Result<(), Unsupported> {
        if self.given_for_all(called, given)?.is_empty() {
            return Ok(());
        }
        self.unsupported(
            "a call through a bound, of a method with its own `for<'a>` bound on a generic associated type; declare the bound on that type",
        )
    }

    /// An impl that sets such a type states the same bound in another form, which no rule gives.
    pub(super) fn check_takes_as_given(
        &mut self,
        declared: &Called<'a>,
        method: &Called<'a>,
        given: &[(Need<'a>, Span<'a>)],
    ) -> Result<(), Unsupported> {
        for other in &self.given_for_all(declared, given)? {
            for (need, _, taken) in &self.needs_and_spans(method, Span::TheCall)? {
                if *taken == 0 && self.is_same_need(need, other) {
                    return self.unsupported(
                        "passing an impl whose method has its own `for<'a>` bound on a generic associated type",
                    );
                }
            }
        }
        Ok(())
    }

    /// For each of an impl's method's needs, whether it is given, and the logic's term for where.
    pub(super) fn given_positions(
        &mut self,
        method: &Called<'a>,
        given: &[(Need<'a>, Span<'a>)],
    ) -> Result<(Vec<bool>, Expr<'a>), Unsupported> {
        let (x, mut are_given, mut positions) = (self.exprs, Vec::new(), Vec::new());
        for (need, span, _) in &self.needs_and_spans(method, Span::TheCall)? {
            let found = self.position_in_given(need, *span, given);
            are_given.push(found.is_some());
            positions.push(match found {
                Some(position) => x.call("given_at", &[x.number(super::count(position))]),
                None => x.library("shown_anyway"),
            });
        }

        let mut all = x.library("no_positions");
        while let Some(one) = positions.pop() {
            all = x.apply(one, &[all]);
        }
        Ok((are_given, all))
    }

    pub(super) fn position_in_given(
        &self,
        need: &Need<'a>,
        span: Span<'a>,
        given: &[(Need<'a>, Span<'a>)],
    ) -> Option<usize> {
        for (position, (other, its_span)) in given.iter().enumerate() {
            // The impl may have its own bound for another span, as `T: 'a` is.
            if *its_span == span
                && (super::is_same_lifetime(need, other) || self.is_same_need(need, other))
            {
                return Some(position);
            }
        }
        None
    }
}
