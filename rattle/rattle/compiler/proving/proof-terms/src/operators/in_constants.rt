// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In a constant with a value, every operand computes. So an operator's goal comes with its answer.

use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Node};

impl<'a> Builder<'a> {
    pub(super) fn ask_of_operator(&mut self, name: &str, claim: Typed<'a>) -> Expr<'a> {
        match self
            .value_of_constant(self.own)
            .and(self.by_computing(claim.term))
        {
            Some(proof) => self.ask_answered(name, claim, proof),
            None => self.ask(name, claim),
        }
    }

    /// For a claim whose operands compute. The compiler has found that it holds, but a word may not fit in
    /// 32 bits, and then this fails.
    pub(super) fn by_computing(&self, claim: Expr<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        if let Node::Apply(function, second) = x.node(claim)
            && let Some(first) = self.argument_of(function, "Both")
        {
            return Some(x.pair(self.by_one_test(first)?, self.by_one_test(second)?));
        }
        self.by_one_test(claim)
    }

    fn by_one_test(&self, claim: Expr<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        let Node::Apply(function, last) = x.node(claim) else {
            return None;
        };
        if function == x.library("NotNan") {
            return Some(x.unit());
        }

        let Node::Apply(head, first) = x.node(function) else {
            return None;
        };
        let lemma = if head == x.library("NaturalAtMost") {
            x.call("literal_at_most", &[first, last])
        } else if head == x.library("IntegerAtMost") {
            x.call("signed_literal_at_most", &[first, last])
        } else if head == x.library("NaturalLess") {
            self.literal_below(first, last)?
        } else if head == x.library("InRange") {
            let Node::Apply(sort, int) = x.node(first) else {
                return None;
            };
            match self.argument_of(sort, "sort_of") {
                Some(target) => x.call("literal_is_isize", &[target, last]),
                None => x.call("literal_fits", &[int, last]),
            }
        } else if self.argument_of(head, "Unequal").is_some() {
            x.call("literal_is_nonzero", &[first])
        } else {
            return None;
        };
        Some(x.apply(lemma, &[x.refl()]))
    }

    /// It still needs the test's equation.
    fn literal_below(&self, number: Expr<'a>, bound: Expr<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        if let Some(target) = self.argument_of(bound, "address_space") {
            return Some(x.call("literal_is_usize", &[target, number]));
        }
        let Some(word) = self.argument_of(bound, "width") else {
            return Some(x.call("literal_below", &[number, bound]));
        };

        // Then the amount may be over 31, which a tactic shows from `wide_words`.
        if self.plan.knows_word_size {
            return None;
        }

        if let Some(target) = self.argument_of(word, "unsigned_word") {
            return Some(x.call("literal_shifts_usize", &[target, number]));
        }
        let target = self.argument_of(word, "signed_word")?;
        Some(x.call("literal_shifts_isize", &[target, number]))
    }

    pub(super) fn argument_of(&self, call: Expr<'a>, function: &'static str) -> Option<Expr<'a>> {
        match self.exprs.node(call) {
            Node::Apply(it, argument) if it == self.exprs.library(function) => Some(argument),
            _ => None,
        }
    }
}
