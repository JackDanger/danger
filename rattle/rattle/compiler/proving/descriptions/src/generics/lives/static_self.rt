// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound has a method that says `where Self: 'static` only if the header gives that.

use crate::generics::lives::live_forever;
use crate::generics::{Assumed, Generics};
use crate::terms::word;
use crate::values::{Node, Region};
use antt::Term;
use types::KindRef;

impl<'a> Generics<'a> {
    /// The logic's `Also` for each method that a bound leaves out.
    pub(super) fn methods_left_out(&self, bound: &Assumed<'a>) -> Vec<Term> {
        let mut all = Vec::new();
        for (index, method) in bound.of.methods().iter().enumerate() {
            if method.needs_static_self() && !self.has_static_self(bound) {
                all.push(word("without_method").apply(Term::Number(index as u64)));
            }
        }
        all
    }

    fn has_static_self(&self, bound: &Assumed<'a>) -> bool {
        if self.is_picked_by_a_call(bound) {
            return self.is_declared_static(bound);
        }
        let Some(subject) = bound.at.values.first() else {
            return false;
        };
        if let Node::Type(name) = subject.as_added() {
            return self.lives_forever(name);
        }

        let mut rest = self.components_of(subject);
        rest.variables.retain(|it| !self.lives_forever(it));
        let is_for_all = rest
            .regions
            .iter()
            .any(|it| matches!(it, Region::OfBound(_)));
        !bound.is_by_lifetimes && !is_for_all && live_forever(&rest)
    }

    /// Whether it is a method's own. Only those are described outside a header.
    fn is_picked_by_a_call(&self, bound: &Assumed<'a>) -> bool {
        matches!(self.item.kind(), KindRef::Function(it) if it.is_method())
            && (!self.is_header || self.is_own_bound(&bound.witness))
    }

    /// Such a bound has to be the same in each impl, so this goes by what its trait says of its `Self`.
    pub(super) fn is_declared_static(&self, bound: &Assumed<'a>) -> bool {
        if let KindRef::Function(method) = self.item.kind()
            && let Some(subject) = bound.at.values.first()
            && self.is_picked_by_a_call(bound)
        {
            for (index, position) in method.static_in_own_bounds() {
                if let Some(own) = self.own.values.get(index)
                    && let Some((at, _)) = self.asked.iter().find(|it| it.1.is(own))
                    && matches!(at.values.get(position), Some(it) if it.is(subject))
                {
                    return true;
                }
            }
        }
        false
    }

    fn lives_forever(&self, variable: &String) -> bool {
        self.lives
            .variables
            .iter()
            .any(|it| it.0 == *variable && it.1 == Region::Static)
    }
}
