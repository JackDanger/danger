// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sum that says which way into a join ran.
//!
//! A way has the entries of the joins inside it. So a sum with deeply nested ones gets a definition, which
//! records and the sums around it cite.

use crate::Role;
use crate::builder::{Builder, State};
use crate::certificate::known::{Entry, NamedRecord, Record};
use crate::flow::joins::Varying;
use crate::terms::expr::{Binder, Braces, Expr, Node, plus};
use std::sync::Arc;

/// A sum has a definition if this many joins are nested in it.
const DEEPEST_UNNAMED: u32 = 3;

pub(crate) const BRANCH: &str = "branch";

#[derive(Drop)]
pub(crate) struct Sum<'a> {
    /// How many joins are nested in it.
    depth: u32,
    definition: Option<Definition<'a>>,
}

#[derive(Drop)]
struct Definition<'a> {
    /// A function of a value of `before`, and of the entry's varying parts.
    function: Expr<'a>,
    before: Arc<Record<'a>>,
}

#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) enum Form {
    Type,
    /// The same, in a definition that takes `before`.
    Defined,
    Value,
}

impl<'a> Builder<'a> {
    /// Adds the last part of a join's entry. `last` is the last of `ends`.
    pub(super) fn add_sum(
        &mut self,
        entry: Entry<'a>,
        before: &NamedRecord<'a>,
        last: &State<'a>,
        ends: &[State<'a>],
    ) {
        let (x, mut depth, mut definition) = (self.exprs, 0, None);
        for end in ends {
            for step in &end.entries_after(Some(before.record.number)) {
                if let Some(inner) = self.asked.parts.sum_of(*step) {
                    depth = depth.max(plus(inner.depth, 1));
                }
            }
        }

        if depth >= DEEPEST_UNNAMED {
            let mut ty = x.add(Node::UniverseOfBody);
            let mut body = x.as_written(self.ways(Form::Defined, entry, before, last, ends));
            for (binder, domain, _) in self.varying_parts(entry).iter().rev() {
                ty = x.pi(*binder, *domain, ty);
                body = x.lambda(*binder, body);
            }
            let function = self.declare_plain(
                &format!("ways-{}", entry.number),
                Role::Abbreviation,
                x.pi(x.common("before"), before.record.ty, ty),
                x.function(&["before"], body),
            );
            self.note_helper();
            definition = Some(Definition {
                function,
                before: before.record.clone(),
            });
        }

        let ways = self.ways(Form::Type, entry, before, last, ends);
        self.add_part(entry, BRANCH, ways, x.unit());
        self.asked.parts.set_sum(entry, Sum { depth, definition });
    }

    fn ways(
        &self,
        form: Form,
        entry: Entry<'a>,
        before: &NamedRecord<'a>,
        last: &State<'a>,
        ends: &[State<'a>],
    ) -> Expr<'a> {
        let mut ways = self.way(form, before, last, entry);
        for end in ends.iter().rev().skip(1) {
            let way = self.way(form, before, end, entry);
            ways = self.exprs.call("Either", &[way, ways]);
        }
        ways
    }

    /// What one way in has learned, and what it left in each changed place.
    pub(super) fn way(
        &self,
        form: Form,
        before: &NamedRecord<'a>,
        end: &State<'a>,
        entry: Entry<'a>,
    ) -> Expr<'a> {
        let (x, mut fields) = (self.exprs, Vec::new());
        for step in &end.entries_after(Some(before.record.number)) {
            let field = match form {
                Form::Type => self.asked.parts.ty(x, *step),
                Form::Defined => self.declared_type(*step, &before.record, x.the("before")),
                Form::Value => x.known(*step, None),
            };
            fields.push((step.binder, field));
        }
        for part in self.asked.parts.of(entry) {
            if let Some(Varying::Value(place)) = part.stands_for
                && !matches!(end.binding(self.function.places().root(place)), Some(it) if it.has_value)
            {
                continue;
            }
            if let Some(value) = self.brought_by(end, part) {
                let is = x.call("Equal", &[part.ty, part.term, value]);
                fields.push((
                    x.common(&format!("{}-is", x.text(part.binder.name))),
                    if form == Form::Value { x.refl() } else { is },
                ));
            }
        }
        let braces = if form == Form::Value {
            Braces::Value
        } else {
            Braces::Telescope
        };
        x.record(braces, &fields)
    }

    /// An entry's type, where `known` is a value of `opened` and the entries since are in scope.
    pub(crate) fn declared_type(
        &self,
        entry: Entry<'a>,
        opened: &Record<'a>,
        known: Expr<'a>,
    ) -> Expr<'a> {
        let (x, parts) = (self.exprs, &self.asked.parts);
        let Some(
            Sum {
                definition: Some(definition),
                ..
            },
        ) = parts.sum_of(entry)
        else {
            return parts.ty(x, entry);
        };
        let Some(before) = definition.before.extending(x, opened, known) else {
            return parts.ty(x, entry);
        };

        let mut ways = x.apply(definition.function, &[before]);
        for (_, _, term) in &self.varying_parts(entry) {
            ways = x.apply(ways, &[*term]);
        }
        let mut fields = Vec::new();
        for part in parts.of(entry) {
            let is_sum = part.binder.name == x.word(BRANCH);
            fields.push((part.binder, if is_sum { ways } else { part.ty }));
        }
        x.record(Braces::Telescope, &fields)
    }

    /// Each one's binder, type and term.
    fn varying_parts(&self, entry: Entry<'a>) -> Vec<(Binder<'a>, Expr<'a>, Expr<'a>)> {
        let mut varying = Vec::new();
        for part in self.asked.parts.of(entry) {
            if part.stands_for.is_some() {
                varying.push((part.binder, part.ty, part.term));
            }
        }
        varying
    }
}
