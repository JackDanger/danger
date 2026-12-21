// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an `await` does to the turns of the loops around it.
//!
//! Only the innermost loop notes that a future was sure to suspend, and only if it has no bound.

use crate::builder::{Builder, Measure, State};
use crate::certificate::known::Entry;
use crate::flow::joins::Varying;
use crate::handles::Await;
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;

/// Of the innermost loop's turn.
pub(crate) fn has_suspended<'a>(state: &State<'a>) -> Option<Expr<'a>> {
    (*state.measures.last()?)?.has_suspended
}

impl<'a> Builder<'a> {
    /// The future had this first value, and gave this output.
    pub(super) fn continue_turns(
        &mut self,
        it: Await<'a>,
        ty: &Type<'a>,
        first: Value<'a>,
        output: Expr<'a>,
    ) {
        let (x, _, went_on) = (self.exprs, self.assume("later"), self.assume("went_on"));
        let suspends = self.written_suspends(it);

        let measures = std::mem::take(&mut self.state.measures);
        for position in 0..measures.len() {
            let depth = measures.len() - position - 1;
            let next = match (measures[position], suspends) {
                (Some(turn), Some(member)) if depth == 0 && turn.bound.is_none() => {
                    let decoded = x.apply(member, &[self.decode(ty, first.model)]);
                    let stated = Typed::apply(x, member, &[first.typed]);
                    Some(self.maybe_suspended(turn, decoded, stated, went_on, output))
                }
                (Some(turn), _) => Some(Measure {
                    is_size: x.call(
                        if turn.bound.is_some() {
                            "countdown_goes_on"
                        } else {
                            "turn_goes_on"
                        },
                        &[x.number(count(depth)), went_on, turn.is_size],
                    ),
                    ..turn
                }),
                (None, _) => None,
            };
            self.state.measures.push(next);
        }
    }

    /// That member of the future's impl, unless it keeps the default.
    fn written_suspends(&mut self, it: Await<'a>) -> Option<Expr<'a>> {
        let witness = self.plain_type(it.witness);
        let (_, stated, _) = self.in_own_scope(&witness).ok()?;
        let (id, summaries) = (stated.as_impl()?.id(), self.plan.summaries());
        if summaries.find(id).is_none() || summaries.keeps_default(id, "suspends") {
            return None;
        }
        let members = self.goal_members(&witness);
        Some(self.exprs.field(members, "suspends"))
    }

    fn maybe_suspended(
        &self,
        turn: Measure<'a>,
        decoded: Expr<'a>,
        stated: Typed<'a>,
        went_on: Expr<'a>,
        output: Expr<'a>,
    ) -> Measure<'a> {
        let x = self.exprs;
        let waits = x.field(x.lowered(x.field(x.the("at_once"), "2")), "waits");
        let is_size = x.call(
            "turn_may_suspend",
            &[
                decoded,
                stated.term,
                x.along(stated.path),
                went_on,
                turn.is_size,
                x.function(&["at_once"], x.apply(waits, &[output, x.refl()])),
            ],
        );
        let has_suspended = match turn.has_suspended {
            Some(earlier) => x.call("boolean_or", &[earlier, stated.term]),
            None => stated.term,
        };
        Measure {
            has_suspended: Some(has_suspended),
            is_size,
            ..turn
        }
    }

    /// If the ways into a join differ in whether they suspended, its entry gets a part for that.
    pub(crate) fn join_suspensions(&mut self, entry: Entry<'a>, ends: &[State<'a>]) {
        let first = has_suspended(&self.state);
        if ends.iter().all(|end| has_suspended(end) == first) {
            return;
        }
        let ty = self.exprs.library("Boolean");
        let part = self.add_varying(entry, "has-suspended", ty, Varying::Suspended);
        if let Some(Some(turn)) = self.state.measures.last_mut() {
            turn.has_suspended = Some(part);
        }
    }
}
