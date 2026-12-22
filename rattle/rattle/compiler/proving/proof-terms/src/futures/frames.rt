// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async fn`'s frame, and its residents, which are the variables that live there.

use crate::builder::{Binding, Builder, State};
use crate::handles::{Coroutine, Home, Kept, Place, Resident, Slot, Variable};
use crate::ownership::places::{CURSOR, TAG, UNIT};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, count, plus, sum};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::walks::Pending;
use types::Scalar;

impl<'a> Builder<'a> {
    // Slots. The fields come first, then their flags, and then those that variables share.

    fn flags_of(&self, variables: &[Variable<'a>]) -> Vec<Place<'a>> {
        let mut flags = Vec::new();
        for place in &self.function.flagged() {
            if variables.contains(&self.function.places().root(*place)) {
                flags.push(*place);
            }
        }
        flags
    }

    fn saved_flags(&self, coroutine: Coroutine<'a>) -> Vec<Place<'a>> {
        let mut variables = coroutine.fields();
        for (_, sharing) in &coroutine.shared() {
            variables.extend_from_slice(sharing);
        }
        self.flags_of(&variables)
    }

    fn slot_of(&self, resident: Resident<'a>) -> Expr<'a> {
        let coroutine = resident.coroutine();
        self.exprs.number(count(match resident.slot() {
            Slot::Field(field) => field,
            Slot::Shared(shared) => sum(
                coroutine.fields().len() + self.saved_flags(coroutine).len(),
                shared,
            ),
        }))
    }

    /// The checker's list of `Kept`.
    pub(crate) fn kept_locals(&self, kept: Kept<'a>) -> Expr<'a> {
        let (coroutine, kept) = (kept.coroutine(), kept.residents());
        let (x, flags, mut all) = (self.exprs, self.saved_flags(coroutine), Vec::new());
        for (variable, resident) in &kept {
            let how = if let Home::InFrame(_) = self.function.declaration(*variable).home {
                x.library("pointing")
            } else {
                x.library("copied")
            };
            all.push(x.apply(how, &[self.local(*variable), self.slot_of(*resident)]));
        }

        for (position, place) in flags.iter().enumerate() {
            let root = self.function.places().root(*place);
            if kept.iter().any(|it| it.0 == root)
                && let Some(flag) = self.flag_local(*place)
            {
                all.push(x.call(
                    "copied",
                    &[flag, x.number(count(coroutine.fields().len() + position))],
                ));
            }
        }
        x.list(&all)
    }

    pub(crate) fn frame_info(&mut self, coroutine: Coroutine<'a>) -> Expr<'a> {
        let (x, mut slots) = (self.exprs, Vec::new());
        for field in &coroutine.fields() {
            let ty = self.variable_type(*field, &[]);
            slots.push(x.call("a_value", &[x.number(self.type_number(&ty))]));
        }
        for flag in &self.saved_flags(coroutine) {
            slots.push(x.call("a_flag", &[self.local(self.function.places().root(*flag))]));
        }
        for (shared, _) in &coroutine.shared() {
            let ty = self.plain_type(*shared);
            self.open_overlaps(&ty);
            slots.push(x.call("a_value", &[x.number(self.type_number(&ty))]));
        }

        let unit = self.scalar_type(Scalar::Unit);
        x.value(&[
            (
                "mir",
                self.import(&quote::quote_ty(coroutine.erased_frame()), &[]),
            ),
            ("slots", x.list(&slots)),
            (
                "finished",
                x.number(plus(count(coroutine.await_count()), 1)),
            ),
            ("argument_type", x.number(self.pinned_number(&unit))),
            ("cursor", x.number(self.scratch(CURSOR))),
            ("tag", x.number(self.scratch(TAG))),
            ("unit", x.number(self.scratch(UNIT))),
        ])
    }

    fn open_overlaps(&mut self, whole: &Type<'a>) {
        let mut pending = Pending::of(whole);
        while let Some(ty) = pending.next() {
            if let Form::Overlap(first, second) = ty.form() {
                self.note_opened(ty);
                pending.enter_one(second);
                pending.enter_one(first);
            }
        }
    }

    // Residents

    /// Only an `async fn` has any.
    fn resident(&mut self, variable: Variable<'a>) -> Option<Expr<'a>> {
        let Home::InFrame(resident) = self.function.declaration(variable).home else {
            return None;
        };
        Some(self.resident_of(variable, resident))
    }

    fn resident_of(&mut self, variable: Variable<'a>, resident: Resident<'a>) -> Expr<'a> {
        let x = self.exprs;
        let housing = x.call("in_slot", &[self.slot_of(resident)]);
        let ty = self.variable_type(variable, &[]);
        x.call(
            "resident",
            &[
                self.local(variable),
                x.number(self.type_number(&ty)),
                housing,
            ],
        )
    }

    pub(crate) fn task_step(&mut self, step: Expr<'a>) {
        let (x, rest) = (self.exprs, self.exprs.hole());
        x.fill(
            self.state.rest.steps,
            x.call("in_task", &[step, x.at(rest)]),
        );
        self.state.rest.steps = rest;
    }

    pub(crate) fn find_again(&mut self, wanted: body::Variable) {
        if let Some(&variable) = self.walk.in_scope.iter().find(|it| it.get() == wanted)
            && let Home::InFrame(resident) = self.function.declaration(variable).home
        {
            let arguments = [self.local(variable), self.slot_of(resident)];
            self.task_step(self.exprs.call("find_again", &arguments));
        }
    }

    /// Its home is the frame.
    pub(crate) fn reside(&mut self, variable: Variable<'a>, resident: Resident<'a>) {
        let (x, ty) = (self.exprs, self.variable_type(variable, &[]));
        let resident = self.resident_of(variable, resident);
        self.task_step(x.call("reside", &[resident, x.list(&self.all_lifetimes(&ty))]));

        let value = Value {
            model: x.library("nil"),
            typed: Typed::fixed(self.decode(&ty, x.library("nil"))),
        };
        self.state.variables.push(Binding {
            variable,
            ty,
            value,
            has_value: false,
        });
        self.note_moved(self.function.places().of(variable));
    }

    /// Each resident among them gives its memory back, in this order.
    pub(crate) fn vacate(&mut self, variables: &[Variable<'a>]) {
        for variable in variables {
            if let Some(resident) = self.resident(*variable) {
                self.unpin(*variable);
                self.task_step(self.exprs.call("vacate", &[resident]));
                self.forget(*variable);
            }
        }
    }

    /// Before an `exit` to a statement that began in this state, or before a `return`.
    pub(crate) fn vacate_since(&mut self, outer: Option<&State<'a>>) {
        for variable in self.walk.to_vacate.clone().iter().rev() {
            if !matches!(outer, Some(state) if state.binding(*variable).is_some()) {
                self.vacate(&[*variable]);
            }
        }
    }

    /// Adds the residents to a loop's head.
    pub(crate) fn with_residents(&mut self, state: Expr<'a>) -> Expr<'a> {
        let Some(future) = self.future else {
            return state;
        };
        let (x, mut residents) = (self.exprs, Vec::new());
        for variable in self.walk.in_scope.clone().iter().rev() {
            if let Some(resident) = self.resident(*variable) {
                residents.push(resident);
            }
        }

        let complete = if self.own.id() == future.items.poll.id() {
            x.library("task_state")
        } else {
            x.library("cancel_state")
        };
        x.apply(complete, &[self.cite("tables"), x.list(&residents), state])
    }
}
