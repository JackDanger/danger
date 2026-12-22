// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proves that an `FnMut` keeps the captures that it only reads, so its author owes just what they wrote.

use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Braces, Expr, Node};
use statements::{BESIDE_KEPT, Kept};

impl<'a> Builder<'a> {
    /// A proof of the `post`, if it has such parts.
    pub(crate) fn ensure_with_kept(&mut self, goal: &str, returned: Expr<'a>) -> Option<Expr<'a>> {
        let (x, kept) = (self.exprs, self.plan.summaries().kept(self.own.id())?);
        let (receiver, claim) = self.beside_kept(returned)?;
        let answer = self.ask(goal, Typed::fixed(claim));

        let mut proofs = Vec::new();
        for capture in &kept.captures {
            proofs.push(match self.known_to_keep(receiver, capture) {
                Some(proof) => proof,
                None => self.ask_to_keep(goal, receiver, capture),
            });
        }
        let written = x.lowered(x.call("as_typed", &[claim, answer]));
        Some(x.lifted(self.with_kept(kept, written, &proofs)?))
    }

    /// The `&mut` to the closure, and the written clauses.
    fn beside_kept(&self, returned: Expr<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        let [receiver, tuple] = self.state.parameters.as_slice() else {
            return None;
        };
        let (receiver, tuple) = (receiver.original.typed.term, tuple.original.typed.term);
        let clause = self.cite_at(self.own, BESIDE_KEPT, &self.itself().arguments);
        self.note_clause(clause, self.own, "ensures");

        let values = [self.state.this_call.typed.term, receiver, tuple, returned];
        Some((receiver, self.exprs.apply(clause, &values)))
    }

    /// From the equation for the closure's last value, if that has the capture as it was.
    fn known_to_keep(&self, receiver: Expr<'a>, capture: &str) -> Option<Expr<'a>> {
        let x = self.exprs;
        let before = x.field(x.field(receiver, "old"), capture);
        for entry in &self.state.entries() {
            if let [only] = self.asked.parts.of(*entry)
                && let Node::Apply(equation, last) = x.node(only.ty)
                && let Some((_, subject)) = x.split(equation, "Equal")
                && subject == x.field(receiver, "new")
                && x.field(last, capture) == before
            {
                let ends = x.call("as_typed", &[only.ty, only.term]);
                return Some(x.along(x.field(x.on(ends), capture)));
            }
        }
        None
    }

    /// A statement that is proved by hand may count as changing every capture.
    fn ask_to_keep(&mut self, goal: &str, receiver: Expr<'a>, capture: &str) -> Expr<'a> {
        let (x, mut claim) = (
            self.exprs,
            self.import(&quote::cite("std", "Path", "◌≡◌"), &[]),
        );
        for side in ["new", "old"] {
            claim = x.apply(claim, &[x.field(x.field(receiver, side), capture)]);
        }
        self.ask(&format!("{goal}-keeps-{capture}"), Typed::fixed(claim))
    }

    fn with_kept(&self, kept: &Kept, written: Expr<'a>, proofs: &[Expr<'a>]) -> Option<Expr<'a>> {
        let (x, mut fields) = (self.exprs, Vec::new());
        if kept.fields.is_empty() {
            let (last, earlier) = proofs.split_last()?;
            return Some(x.pair(written, x.nested(earlier, *last)));
        }

        for name in &kept.fields {
            fields.push((x.common(name), x.field(written, name)));
        }
        for (capture, proof) in kept.captures.iter().zip(proofs.iter()) {
            fields.push((x.common(&format!("keeps-{capture}")), *proof));
        }
        Some(x.record(Braces::Value, &fields))
    }
}
