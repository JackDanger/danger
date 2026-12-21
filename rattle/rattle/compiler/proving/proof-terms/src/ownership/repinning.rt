// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reborrowing a `&pin mut`, which needs nothing of its referent's type.
//!
//! The checker has no places behind one. So a loan of the referent is a loan of the place that holds it.

use crate::Unsupported;
use crate::builder::{Builder, State};
use crate::handles::{Operand, Place, Rvalue, Statement, Step, Variable};
use crate::ownership::places::CURSOR;
use crate::ownership::values::Value;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use types::{Access, Head};

impl<'a> Builder<'a> {
    /// Whether the function does more with a `&pin mut`'s referent than pin it again.
    pub(crate) fn goes_behind(&self, reference: Place<'a>) -> bool {
        let Some(referent) = self.function.places().find(reference, Step::Deref) else {
            return false;
        };
        for point in self.function.body().points() {
            let used = match self.function.statement(point) {
                Statement::Assign(_, Rvalue::Borrow(Access::Pinned, it)) if it == referent => {
                    continue;
                }
                Statement::Assign(
                    _,
                    Rvalue::Read(it)
                    | Rvalue::Take(it)
                    | Rvalue::Borrow(_, it)
                    | Rvalue::VariantOf(it)
                    | Rvalue::Reborrow(it),
                )
                | Statement::Write(it, _)
                | Statement::Replace(it, ..)
                | Statement::Switch(it, ..) => it,
                _ => continue,
            };
            if self.contains(referent, used) {
                return true;
            }
        }
        false
    }

    /// Whether the checker has a `&pin mut` there.
    pub(crate) fn is_pinning(&self, place: Place<'a>) -> bool {
        self.head_of(place) == Head::Reference(Access::Pinned) && !self.is_mut(place)
    }

    /// If the place is the referent of such a reference, the place of that.
    pub(crate) fn pinned_by(&self, place: Place<'a>) -> Option<Place<'a>> {
        let (parent, _) = self.function.places().split(place)?;
        if self.is_pinning(parent) {
            Some(parent)
        } else {
            None
        }
    }

    /// For a place in memory that is overwritten, dropped or ended.
    pub(crate) fn check_not_repinned(&self, place: Place<'a>) -> Result<(), Unsupported> {
        for loan in &self.state.loans {
            if self.is_pinning(loan.place) && self.contains(place, loan.place) {
                return Err(self.refuse("a reborrow that outlasts the place of its `&pin mut`"));
            }
        }
        Ok(())
    }

    /// Before an `exit` to a statement that began in this state, or before a `return`.
    pub(crate) fn check_none_left_repinned(
        &self,
        outer: Option<&State<'a>>,
    ) -> Result<(), Unsupported> {
        for loan in &self.state.loans {
            let variable = self.function.places().root(loan.place);
            if !self.is_in_local(variable)
                && self.is_part_of_variable(loan.place)
                && self.is_pinning(loan.place)
                && !matches!(outer, Some(state) if state.binding(variable).is_some())
            {
                return self.check_not_repinned(loan.place);
            }
        }
        Ok(())
    }

    fn is_part_of_variable(&self, mut place: Place<'a>) -> bool {
        while let Some((parent, step)) = self.function.places().split(place) {
            if matches!(step, Step::Deref) && !self.is_receiver(parent) {
                return false;
            }
            place = parent;
        }
        true
    }

    /// `&pin mut *reference`
    pub(crate) fn reborrow_pinned(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        key: Expr<'a>,
        reference: Place<'a>,
        referent: Place<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        self.break_above(reference)?;
        self.note_lent(reference, Access::Pinned, key);
        let cursor = if self.is_whole_local(reference) {
            self.local_of(self.function.places().root(reference))
        } else {
            self.scratch(CURSOR)
        };
        let (x, found, kind) = (self.exprs, self.reach(reference, cursor)?, self.kind(ty));
        let step = x.call(
            "reborrow_pinned",
            &[self.local(variable), kind, key, found, x.number(cursor)],
        );
        self.step("with_pin", &[step]);
        self.lent_value(ty, referent, name)
    }

    /// The same, of a variable that is never used again.
    pub(crate) fn pass_on_pinned(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        old: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        if self.is_in_local(old) {
            let (_, value) = self.argument(Operand::Move(old))?;
            self.pass_from(variable, ty, self.local(old));
            return Ok(value);
        }

        // The code loads it into the cursor, which counts as moving it there.
        let (whole, cursor) = (self.function.places().of(old), self.scratch(CURSOR));
        let (held, found) = (self.type_of(whole), self.reach(whole, cursor)?);
        let (cursor, kind) = (self.exprs.number(cursor), self.kind(&held));
        self.step("take", &[cursor, kind, found]);

        let value = self.value_at(whole);
        self.set_value(whole, value);
        self.note_moved(whole);
        self.pass_from(variable, ty, cursor);
        self.step("discard", &[cursor]);
        Ok(value)
    }

    fn pass_from(&mut self, variable: Variable<'a>, ty: &Type<'a>, local: Expr<'a>) {
        let (x, kind) = (self.exprs, self.kind(ty));
        let step = x.call("pass_on_pinned", &[self.local(variable), kind, local]);
        self.step("with_pin", &[step]);
    }
}
