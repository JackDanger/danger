// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A name for a temporary whose expression has grown large. Without it, each `s.x ^= s.x >> 7` would double the proof.

use crate::builder::Builder;
use crate::handles::{Rvalue, Statement, Variable};

/// Of an operator's result, as goals see it.
const MOST_NODES: u32 = 512;

impl<'a> Builder<'a> {
    pub(crate) fn name_large_result(&mut self, statement: Statement<'a>) {
        match statement {
            Statement::Assign(variable, Rvalue::Unary(..) | Rvalue::Binary(..) | Rvalue::Cast(_))
            | Statement::Call(variable, ..) => self.name_if_large(variable),
            Statement::Assign(variable, Rvalue::Construct(..)) if self.repeats_itself(variable) => {
                self.name_if_large(variable)
            }
            _ => {}
        }
    }

    /// A constant's result has to compute to its value, so it gets no name.
    pub(super) fn name_if_large(&mut self, variable: Variable<'a>) {
        if !self.has_large_term(variable) || self.value_of_constant(self.own).is_some() {
            return;
        }
        let bound = &self.binding(variable);
        let (old, is) = (bound.value, self.exprs.refl());
        let value = self.named_result("large_term", &bound.ty, old.typed, variable, old.model, is);
        self.define(variable, &bound.ty, value);
    }

    /// A long literal stays as it is written.
    fn repeats_itself(&self, variable: Variable<'a>) -> bool {
        match self.state.binding(variable) {
            Some(it) if self.has_large_term(variable) => self.exprs.repeats(it.value.typed.term),
            _ => false,
        }
    }

    fn has_large_term(&self, variable: Variable<'a>) -> bool {
        match self.state.binding(variable) {
            Some(it) => self.exprs.has_more_nodes(it.value.typed.term, MOST_NODES),
            None => false,
        }
    }
}
