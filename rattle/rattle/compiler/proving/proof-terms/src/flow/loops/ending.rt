// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The goals that show that a loop ends.
//!
//! A measure that may read a last value needs a bound that doesn't. The checker counts down from the
//! bound, and each cut says that the measure is within the count.

use crate::builder::{Builder, Measure};
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    /// There is one if the author gives it.
    pub(super) fn declare_bound(&mut self, name: &str) -> Option<Expr<'a>> {
        if !self.is_declared(&self.bound_name(name)) {
            return None;
        }
        Some(self.declare_apart(&format!("{name}-bound"), self.exprs.library("Natural")))
    }

    fn bound_name(&self, name: &str) -> String {
        format!("{}-{name}-bound", self.name)
    }

    /// A note for a loop's `-settled` goal.
    pub(crate) fn bound_text(&self, goal: &str) -> String {
        match goal.strip_suffix("-settled") {
            Some(name) if !name.ends_with("-ghosts") => format!(
                "  -- if that is false, as for a generic value's measure, give `{} : ℕ`\n",
                self.bound_name(name)
            ),
            _ => String::new(),
        }
    }

    /// What a cut says of a measure and the checker's sizes.
    pub(crate) fn turn_claim(&self, measure: Measure<'a>, sizes: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let Some(bound) = measure.bound else {
            let has_suspended = measure.has_suspended.unwrap_or(x.library("false"));
            return x.call("InTurn", &[has_suspended, measure.term, sizes]);
        };
        let reason = self.reason_to_end().unwrap_or(x.library("NoFields"));
        x.call("InCountdown", &[reason, bound, measure.term, sizes])
    }

    /// Before the first turn.
    pub(super) fn show_bounded(&mut self, name: &str, term: Expr<'a>, bound: Expr<'a>) -> Expr<'a> {
        let (x, goal) = (self.exprs, format!("{name}-bounded"));
        let bounded = self.answer_for_reason(&goal, x.call("NaturalAtMost", &[term, bound]));
        x.call("countdown_begins", &[bounded])
    }

    /// Gives the next turn's measure, and the proof from `is_total` that the checker's size falls.
    pub(super) fn show_smaller(
        &mut self,
        name: &str,
        old: Measure<'a>,
        mut new: Measure<'a>,
    ) -> (Measure<'a>, Expr<'a>) {
        let (x, goal) = (self.exprs, format!("{name}-smaller"));
        let less = x.call("Less", &[new.term, old.term]);
        if new.bound.is_none() {
            let smaller = self.ask_fallen(&goal, old, less);
            return (
                new,
                x.call("turn_ends", &[new.is_size, old.is_size, smaller]),
            );
        }

        let turn = [new.term, old.is_size, self.answer_for_reason(&goal, less)];
        let reason = self.show_reason();
        new.is_size = x.call("countdown_turns", &turn);
        (new, x.apply(x.call("countdown_falls", &turn), &[reason]))
    }

    /// A turn that has suspended ends in a later poll than it began in, so its measure needn't fall.
    fn ask_fallen(&mut self, goal: &str, old: Measure<'a>, less: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let Some(has_suspended) = old.has_suspended else {
            return x.constantly(self.answer_if_total(goal, less));
        };
        let went_on = x.call(
            "Equal",
            &[x.library("Boolean"), has_suspended, x.library("false")],
        );
        self.answer_if_total(goal, x.arrow(went_on, less))
    }

    /// The proof may use `is_total`.
    fn answer_if_total(&mut self, goal: &str, claim: Expr<'a>) -> Expr<'a> {
        if !self.has_reason_to_end() {
            return self.answer(goal, claim);
        }
        self.name_this_poll();
        let (x, own) = (self.exprs, self.own_clause("total_if", None));
        let answer = self.answer(goal, x.call("Entails", &[own.term, claim]));
        x.apply(answer, &[own.forward(x, x.the("is_total"))])
    }

    /// The proof is a function, even if there is no reason to assume.
    fn answer_for_reason(&mut self, goal: &str, claim: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        match self.reason_to_end() {
            Some(reason) => self.answer(goal, x.call("Entails", &[reason, claim])),
            None => x.constantly(self.answer(goal, claim)),
        }
    }

    /// Whether goals may assume the function's own `total_if`. A loop under a lock may have to end without it.
    pub(super) fn has_reason_to_end(&self) -> bool {
        self.is_total() && !self.is_total_by_default(self.own) && !self.takes_locks()
    }

    /// That clause, as a countdown assumes it. One may outlast a poll, so it has the clause of some poll.
    pub(super) fn reason_to_end(&self) -> Option<Expr<'a>> {
        let x = self.exprs;
        if !self.has_reason_to_end() {
            return None;
        }
        if !self.is_async() {
            return Some(self.own_clause("total_if", None).term);
        }

        let clause = self.async_clause("total_if", &[Typed::fixed(x.the("poll"))]);
        let of_poll = x.function(&["poll"], clause.term);
        Some(x.call("Tied", &[x.library("ThisCall"), of_poll]))
    }

    /// From `is_total`.
    fn show_reason(&self) -> Expr<'a> {
        let (x, is_total) = (self.exprs, self.exprs.the("is_total"));
        if !self.has_reason_to_end() {
            return x.unit();
        }
        if !self.is_async() {
            return self.own_clause("total_if", None).forward(x, is_total);
        }

        let poll = self.decoded_poll();
        let clause = self.async_clause("total_if", &[Typed::fixed(poll)]);
        x.pair(poll, clause.forward(x, is_total))
    }
}
