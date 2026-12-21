// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each turn of `for i in a..b` knows that its counter is between those, whatever its invariant says.

use super::Loop;
use super::items_left::Counting;
use crate::builder::{Builder, State};
use crate::certificate::known::Entry;
use crate::handles::Body;
use crate::scalars::fixed_width;
use crate::terms::expr::Expr;
use types::Scalar;

/// The part of the loop's entry that says so.
pub(super) const IS_BETWEEN: &str = "is-between";

#[derive(Clone, Copy)]
pub(super) struct Counter<'a> {
    range: Counting<'a>,
    start: Expr<'a>,
}

impl<'a> Builder<'a> {
    /// Adds that part. A 128-bit counter has none, since calls test and advance it.
    pub(super) fn keep_between(
        &mut self,
        entry: Entry<'a>,
        turn: Body<'a>,
        outside: &State<'a>,
    ) -> Option<Counter<'a>> {
        let range = self.counting_in(turn)?;
        if fixed_width(range.int) == Some(128) || !self.is_in_local(range.end) {
            return None;
        }
        let start = self.value_of(outside, range.counter).typed.term;
        let counter = Counter { range, start };
        self.add_part(
            entry,
            IS_BETWEEN,
            self.is_between_now(counter),
            self.exprs.unit(),
        );
        Some(counter)
    }

    fn is_between_now(&self, it: Counter<'a>) -> Expr<'a> {
        let x = self.exprs;
        let (now, end) = (self.term_now(it.range.counter), self.term_now(it.range.end));
        let (less, at_most) = if it.range.int.is_signed() {
            ("IntegerLess", "IntegerAtMost")
        } else {
            ("NaturalLess", "NaturalAtMost")
        };

        let is_within = x.call(at_most, &[now, end]);
        if it.start == x.number(0) {
            return is_within;
        }
        let once_past = x.call("Entails", &[x.call(less, &[it.start, now]), is_within]);
        x.call("Both", &[x.call(at_most, &[it.start, now]), once_past])
    }

    pub(super) fn starts_between(&self, it: &Loop<'a>) -> Option<Expr<'a>> {
        let (x, own) = (self.exprs, it.counter?);
        let end = self.term_now(own.range.end);
        let proof = if own.start == x.number(0) {
            x.call("starts_at_zero", &[end])
        } else if own.range.int.is_signed() {
            x.call("starts_at_integer", &[own.start, end])
        } else {
            x.call("starts_at_natural", &[own.start, end])
        };
        Some(x.convert(self.is_between_now(own), proof, false))
    }

    /// At the end of a turn. It may take a step, so it comes before the jump.
    pub(super) fn stays_between(&mut self, it: &Loop<'a>) -> Option<Expr<'a>> {
        let own = it.counter?;
        let claim = self.is_between_now(own);
        let proof = match self.counts_between(it, own) {
            Some(proof) => proof,
            None => self.answer(&format!("{}-between", it.name), claim),
        };
        Some(self.exprs.convert(claim, proof, false))
    }

    fn counts_between(&mut self, it: &Loop<'a>, own: Counter<'a>) -> Option<Expr<'a>> {
        let (x, range, int) = (self.exprs, own.range, own.range.int);
        let (old, end) = (
            self.value_of(&it.head, range.counter).typed,
            self.value_of(&self.state, range.end).typed,
        );
        let (new, counts) = (self.term_now(range.counter), self.counts_one(it, range)?);
        if own.start == x.number(0) {
            let numbers = [self.unsigned_limit(int).term, old.term, end.term, new];
            return Some(x.apply(x.call("counts_from_zero", &numbers), &counts));
        }

        let numbers = [own.start, old.term, end.term, new];
        let lemma = if int.is_signed() {
            let fits = self.known_proof(self.in_range(Scalar::Int(int), old).term)?;
            let general = x.call("counts_from_integer", &[self.int_ty(int).term]);
            x.apply(x.apply(general, &numbers), &[fits])
        } else {
            let general = x.call("counts_from_natural", &[self.unsigned_limit(int).term]);
            x.apply(general, &numbers)
        };
        let has_started = x.field(self.part_named(it.entry, IS_BETWEEN)?, "0");
        let recalled = self.recall_range(range.end);
        let fits = self.in_range(Scalar::Int(int), end).forward(x, recalled);
        Some(x.apply(x.apply(lemma, &[has_started, fits]), &counts))
    }
}
