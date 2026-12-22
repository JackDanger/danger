// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The indices that have no goal: a literal that is below an array's literal length, and one that the
//! dialect has checked, by reading the length and calling `check_bound`.

use crate::Unsupported;
use crate::builder::{Builder, State};
use crate::handles::{Function, Operand, Place, Rvalue, Statement, Step, Variable};
use crate::ownership::places::CURSOR;
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, Node};
use crate::terms::forms::lang_of;
use crate::terms::instances::Type;
use types::LangItem;

/// A slice's field.
const LENGTH: u32 = 1;

/// The slice whose length this place is.
pub(crate) fn measured_by<'a>(function: Function<'a>, place: Place<'a>) -> Option<Place<'a>> {
    let (parent, step) = function.places().split(place)?;
    let lang = lang_of(function.table().named(function.places().ty(parent)))?;
    let is_slice = matches!(lang, LangItem::RefSlice | LangItem::MutSlice);
    (is_slice && step == Step::Field(LENGTH)).then_some(parent)
}

/// An index that has passed its check, and hasn't changed since.
#[derive(Clone, Copy)]
pub(crate) struct Checked<'a> {
    index: Variable<'a>,
    length: Expr<'a>,
    is_below: Expr<'a>,
}

impl<'a> State<'a> {
    fn checked_below(&self, index: Variable<'a>, length: Expr<'a>) -> Option<Expr<'a>> {
        let found = self
            .checked
            .iter()
            .find(|it| it.index == index && it.length == length);
        Some(found?.is_below)
    }

    pub(crate) fn forget_checked(&mut self, index: Variable<'a>) {
        self.checked.retain(|it| it.index != index);
    }

    /// Keeps those that another way into a join has too.
    pub(crate) fn widen_checked(&mut self, other: &State<'a>) {
        self.checked.retain(|it| other.checked_below(it.index, it.length) == Some(it.is_below));
    }

    /// After a call of `check_bound`, with what it ensures.
    pub(crate) fn note_checked(
        &mut self,
        operands: &[Operand<'a>],
        values: &[Typed<'a>],
        is_below: Expr<'a>,
    ) {
        if let ([Operand::Copy(index), ..], [_, length, ..]) = (operands, values) {
            self.checked.push(Checked {
                index: *index,
                length: length.term,
                is_below,
            });
        }
    }
}

impl<'a> Builder<'a> {
    /// That the index is below this length, as a goal says it.
    pub(crate) fn known_below(&self, index: Variable<'a>, length: Expr<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        if let (Some(literal), Node::Number(count)) = (
            self.state.indices.literal(index),
            x.node(length),
        )
            && literal < count
        {
            return Some(x.call(
                "literal_below",
                &[x.add(Node::Number(literal)), length, x.refl()],
            ));
        }
        match self.state.checked_below(index, length) {
            Some(is_below) => Some(is_below),
            None => self.checked_earlier(index, length),
        }
    }

    /// A receiver is reached again after its call's arguments, which may have written to the slice.
    fn checked_earlier(&self, index: Variable<'a>, length: Expr<'a>) -> Option<Expr<'a>> {
        self.state.checked.iter().find(|it| it.index == index)?;
        let x = self.exprs;
        let position = Typed::fixed(self.value_of(&self.state, index).typed.term);
        for (earlier, is_same) in self.equal_lengths(&self.state, length) {
            if let Some(is_below) = self.state.checked_below(index, earlier) {
                let limit = self.after_equation(is_same, Typed::fixed(earlier));
                let claim = Typed::apply(x, x.library("Less"), &[position, limit]);
                return Some(claim.backward(x, is_below));
            }
        }
        None
    }

    pub(crate) fn measured(&self, place: Place<'a>) -> Option<Place<'a>> {
        measured_by(self.function, place)
    }

    /// Whether later statements rely on what this one learns of each element on its way.
    pub(crate) fn is_testing(&self) -> bool {
        match self.function.statement(self.walk.point) {
            Statement::Switch(..) => true,
            Statement::Assign(_, Rvalue::Read(place)) => self.measured(place).is_some(),
            _ => false,
        }
    }

    pub(crate) fn read_length(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        slice: Place<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, whole) = (self.exprs, self.type_of(slice));
        let Some((is_mut, element)) = self.as_slice(slice, &whole) else {
            return self.unsupported("the length of this type");
        };

        if is_mut && !self.is_behind_shared(slice) {
            let found = self.reach_slice(slice)?;
            self.setting_step(
                "read_length",
                variable,
                ty,
                &[x.call("lent_slice", &[found])],
            );
        } else if self.is_whole_local(slice) {
            let (root, kind) = (self.function.places().root(slice), self.kind(&whole));
            self.argument(Operand::Copy(root))?;
            self.setting_step(
                "read_length",
                variable,
                ty,
                &[x.call("copied_slice", &[self.local(root), kind])],
            );
        } else {
            self.read_seen_length(variable, ty, slice, is_mut)?;
        }

        let (model, is_length, all) = (
            self.assume("length"),
            self.assume("is"),
            self.elements_in(slice),
        );
        let counts = x.call(
            "decoded_count",
            &[self.decoder(element), x.ends(), all.model],
        );
        let decodes = x.call(
            "equal_in_turn",
            &[is_length, x.call("equal_back", &[counts])],
        );
        let length = self.length_of(element, all.typed);
        Ok(Value {
            model,
            typed: self.after_equation(decodes, length),
        })
    }

    fn read_seen_length(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        slice: Place<'a>,
        is_mut: bool,
    ) -> Result<(), Unsupported> {
        // An element on the way has begun the statement's lifetime, and will end it.
        let (x, key, is_begun) = (
            self.exprs,
            self.statement_key(),
            self.has_element_reference(),
        );
        if !is_begun {
            self.step("begin_lifetime", &[key]);
        }
        let (region, seen) = (self.brief_region(slice), self.as_seen(slice, key)?);
        self.setting_step(
            "read_length",
            variable,
            ty,
            &[x.call("seen_slice", &[x.truth(is_mut), region, seen])],
        );
        if !is_begun {
            self.step("discard", &[x.number(self.scratch(CURSOR))]);
            self.step("end_lifetime", &[key]);
        }
        Ok(())
    }
}
