// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `match` reaches an element once for each test and each binding, but goals see it only once.

use crate::builder::{Builder, State};
use crate::certificate::cuts::{carry, tie};
use crate::handles::Place;
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::Expr;

/// An element that a `match` has tested. Neither its array nor its index has changed since.
#[derive(Clone, Copy)]
pub(crate) struct Matched<'a> {
    pub(crate) place: Place<'a>,
    pub(crate) all: Place<'a>,
    /// As a goal has it.
    pub(crate) index: Expr<'a>,
    pub(crate) value: Value<'a>,
    /// That its index is in bounds, as a goal says it.
    pub(crate) bounds: Expr<'a>,
    pub(crate) is_in_bounds: Expr<'a>,
}

impl<'a> State<'a> {
    pub(crate) fn matched_at(&self, place: Place<'a>) -> Option<Matched<'a>> {
        for it in &self.matched {
            if self.indices.is_same(it.place, place) {
                return Some(*it);
            }
        }
        None
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn forget_matched(&mut self, changed: Place<'a>) {
        self.forget_carried(changed);
        let indices = self.state.indices.clone();
        self.state.matched.retain(|it| {
            !indices.contains(changed, it.all) && !indices.depends_on(it.place, changed)
        });
        self.forget_unmatched_retested();
    }

    /// Keeps those that another way into a join has too.
    pub(crate) fn widen_matched(&mut self, other: &State<'a>) {
        self.state.widen_carried(other);
        for it in self.state.matched.clone() {
            let term = it.value.typed.term;
            if !matches!(other.matched_at(it.place), Some(theirs) if theirs.value.typed.term == term)
            {
                self.state.matched.retain(|own| own.place != it.place);
                self.forget_tests(it.place);
            }
        }
    }

    pub(crate) fn restate_matched(&mut self, ties: &mut Vec<Expr<'a>>) {
        self.restate_carried(ties);
        let x = self.exprs;
        for mut it in std::mem::take(&mut self.state.matched) {
            let model = x.call("field_model", &[it.index, self.elements_in(it.all).model]);

            let ty = self.type_of(it.place);
            let (decoded, term) = (self.decode(&ty, model), it.value.typed.term);
            let path = x.on(tie(x, self.value_type(&ty), decoded, term, ties));
            it.value = Value {
                model,
                typed: Typed { term, path },
            };
            it.is_in_bounds = carry(x, it.bounds, ties);
            self.state.matched.push(it);
        }
    }

    pub(crate) fn arrive_matched(&self, target: &State<'a>, ties: &mut Vec<Expr<'a>>) {
        self.arrive_carried(target, ties);
        for wanted in &target.matched {
            if let Some(it) = self.state.matched_at(wanted.place) {
                ties.extend_from_slice(&[self.exprs.along(it.value.typed.path), it.is_in_bounds]);
            }
        }
    }
}
