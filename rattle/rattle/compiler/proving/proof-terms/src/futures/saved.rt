// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals that an `await` copies to the frame.

use crate::builder::{Binding, Builder};
use crate::handles::{Point, Statement, Variable};
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    /// Whether an `await` copies this local to the frame, which it does even once it is spent.
    pub(crate) fn is_saved(&self, variable: Variable<'a>) -> bool {
        self.is_async()
            && self.is_in_local(variable)
            && self.state.binding(variable).is_some()
            // A released slice or `&mut dyn` can't be retired.
            && !self.is_wide_mut(self.function.places().of(variable))
            && self.is_kept_by_an_await(variable)
    }

    pub(crate) fn is_kept_by_an_await(&self, variable: Variable<'a>) -> bool {
        for point in self.function.body().points() {
            if let Statement::Await(it, _) = self.function.statement(point)
                && self.function.variables(it.kept).contains(&variable)
            {
                return true;
            }
        }
        false
    }

    /// A local that can't be retired was held until its last `await`. One that is partly moved or lent isn't
    /// retired after that either, since a later statement may go behind a `&mut` of its type.
    pub(crate) fn is_past_saving(
        &mut self,
        binding: &Binding<'a>,
        key: Expr<'a>,
        before: Point<'a>,
    ) -> bool {
        self.is_saved(binding.variable)
            && !self.is_released(binding)
            && (!self.may_retire(binding, key)
                || self.is_partly_away(binding, key)
                    && !self.may_be_kept_from(binding.variable, before))
    }

    /// No `await` follows a cancel branch, and each one in a loop may run again.
    fn may_be_kept_from(&self, variable: Variable<'a>, start: Point<'a>) -> bool {
        let (mut first, mut is_kept) = (start.index(), false);
        for point in self.function.body().points() {
            let is_around = point.index() < start.index()
                && start.index() < self.function.end_of(point).index();
            match self.function.statement(point) {
                Statement::Await(..) if is_around => return false,
                Statement::Loop(_) if is_around => first = first.min(point.index()),
                Statement::Await(it, _) if first <= point.index() => {
                    is_kept |= self.function.variables(it.kept).contains(&variable)
                }
                _ => {}
            }
        }
        is_kept
    }
}
