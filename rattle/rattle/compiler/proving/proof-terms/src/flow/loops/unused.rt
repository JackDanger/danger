// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checker forgets a variable after its last use, but an invariant still sees its value.
//!
//! That value is a term of the goals, so no cut has to tie it to a model.

use crate::builder::{Binding, Builder, State};
use crate::handles::Variable;
use crate::handles::steps::Join;

impl<'a> State<'a> {
    pub(crate) fn unused_binding(&self, variable: Variable<'a>) -> Option<&Binding<'a>> {
        self.unused.iter().find(|it| it.variable == variable)
    }

    pub(crate) fn note_unused(&mut self, last: Option<Binding<'a>>) {
        if let Some(it) = last {
            self.forget_unused(it.variable);
            self.unused.push(it);
        }
    }

    pub(crate) fn forget_unused(&mut self, variable: Variable<'a>) {
        self.unused.retain(|it| it.variable != variable);
    }

    /// A join has no name for one that its ways differ in.
    pub(crate) fn widen_unused(&mut self, other: &State<'a>) {
        for own in std::mem::take(&mut self.unused) {
            if let Some(theirs) = other.unused_binding(own.variable)
                && theirs.value.typed.term == own.value.typed.term
            {
                self.unused.push(own);
            }
        }
    }
}

impl<'a> Builder<'a> {
    /// What an invariant would see of a variable that is about to be forgotten.
    pub(crate) fn last_binding(&self, variable: Variable<'a>) -> Option<Binding<'a>> {
        let it = self.state.binding(variable)?;
        if self.has_trivial_invariants()
            || self.variable_name(variable).is_empty()
            || !it.has_value
            || self.has_moved_part(self.function.places().of(variable))
        {
            return None;
        }
        Some(it.clone())
    }

    /// Adds the variables that the head lacks, and leaves out any that the loop sets again.
    pub(super) fn note_unused_at(&mut self, head: &Join<'a>) {
        for it in &self.state.variables.clone() {
            if !head.has(it.variable) {
                let last = self.last_binding(it.variable);
                self.state.note_unused(last);
            }
        }
        if self.state.unused.is_empty() {
            return;
        }

        let mentioned = self.function.mentioned_in(self.walk.point);
        for it in std::mem::take(&mut self.state.unused) {
            if self.is_in_scope(it.variable)
                && !head.has(it.variable)
                && !mentioned.contains(&it.variable.get())
            {
                self.state.unused.push(it);
            }
        }
    }
}
