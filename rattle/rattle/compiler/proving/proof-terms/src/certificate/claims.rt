// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `prove!`, whose claim is a goal, and then a fact for the code after it.

use crate::builder::Builder;
use crate::terms::expr::{Binder, Expr, Node};
use crate::terms::refusals::Flaw;
use crate::{Role, Unsupported};
use statements::Selection;

impl<'a> Builder<'a> {
    pub(crate) fn prove_claim(&mut self, number: u32, name: &str) -> Result<(), Unsupported> {
        let (x, arguments) = (self.exprs, self.state.arguments);
        let mut parameters = vec![(x.fresh("args"), self.asked.parts.ty(x, arguments))];
        let mut values = vec![x.known(arguments, None)];
        if let Some(io) = self.state.io {
            parameters.push((x.fresh("io"), x.library("EventsSoFar")));
            values.push(io.so_far(x));
        }
        for (variable_name, it) in &self.named_variables(false) {
            parameters.push((x.fresh(variable_name), self.value_type(&it.ty)));
            values.push(it.value.typed.term);
        }

        let claim = x.apply(self.declare_claim(number, &parameters)?, &values);
        let proof = self.answer(name, claim);
        let entry = self.begin_entry(name);
        self.add_part(entry, "", claim, proof);
        Ok(())
    }

    fn declare_claim(
        &mut self,
        number: u32,
        parameters: &[(Binder<'a>, Expr<'a>)],
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, text) = (
            self.exprs,
            self.found(self.written_claim(number), Flaw::NoText)?,
        );
        if self.names_an_isize(text) {
            return Err(self.refuse("a `prove!` that names an `isize` const parameter"));
        }

        let mut ty = x.add(Node::UniverseOfBody);
        let mut body = x.add(text);
        for (binder, domain) in parameters.iter().rev() {
            ty = x.pi(*binder, *domain, ty);
            body = x.lambda(*binder, body);
        }
        for (binder, value) in self.names_in_clauses()?.iter().rev() {
            let seen = self.seen_by(text, *binder, *value);
            body = x.add(Node::Let(*binder, seen, body));
        }
        Ok(self.declare_plain(&format!("claim-{number}"), Role::Given, ty, body))
    }

    fn written_claim(&self, number: u32) -> Option<Node<'a>> {
        let written = self.written?;
        let span = *written.claims.get(number as usize)?;
        let text = self.exprs.word(written.file.find_snippet(0, span)?);
        let level = statements::level_in(self.written_function().item());
        Some(Node::Snippet(
            text,
            written.file_number,
            span.start(),
            self.exprs.word(level.unwrap_or("")),
        ))
    }

    /// It would see the parameter's bits, which are never negative.
    fn names_an_isize(&self, claim: Node<'a>) -> bool {
        let generics = self.written_function().item().get().generics();
        matches!(claim, Node::Snippet(text, ..) if statements::names_an_isize(generics, text.as_str()))
    }

    /// A const parameter's value in place of its bits.
    fn seen_by(&self, claim: Node<'a>, binder: Binder<'a>, value: Expr<'a>) -> Expr<'a> {
        let Node::Snippet(text, ..) = claim else {
            return value;
        };
        let generics = self.written_function().item().get().generics();
        for (name, from_bits) in &statements::constants_named(generics, text.as_str()) {
            if *name == statements::without_identity(binder.name.as_str()) {
                return self.exprs.apply(self.import(from_bits, &[]), &[value]);
            }
        }
        value
    }

    /// The function's generics and ghost parameters, as its contract names them.
    fn names_in_clauses(&self) -> Result<Vec<(Binder<'a>, Expr<'a>)>, Unsupported> {
        let (x, mut terms, mut names) = (self.exprs, self.terms(), Vec::new());
        let (item, own) = (terms.item, terms.scope.own());
        for (slot, term) in &self.stated(terms.instantiate(item, &own, Selection::Plain))? {
            // antt can't infer the type of a `let` that is the empty record, as a closure's outer ghosts may be.
            let value = self.import(term, &self.first_variables());
            if value != x.unit() {
                names.push((x.fresh(&terms.binder_named(slot)), value));
            }
        }

        for it in &self.own.summary().ghosts {
            names.push((
                x.fresh(it.name.as_str()),
                x.field(x.the("ghosts"), it.name.as_str()),
            ));
        }
        Ok(names)
    }
}
