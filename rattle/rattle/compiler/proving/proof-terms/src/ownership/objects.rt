// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reborrowing a reference to a `dyn`, and releasing a `&mut dyn`. Both go as for a slice.

use crate::Unsupported;
use crate::builder::Builder;
use crate::flow::control::Target;
use crate::handles::{Operand, Place, Variable};
use crate::ownership::places::{CURSOR, TABLE};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::Expr;
use crate::terms::forms::Form;
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    /// If the place has a `&mut dyn`, its `dyn`.
    pub(crate) fn as_mut_object<'t>(
        &self,
        place: Place<'a>,
        ty: &'t Type<'a>,
    ) -> Option<&'t Type<'a>> {
        match ty.form() {
            Form::Object {
                is_mut: true,
                object,
            }
            | Form::PinnedObject(object)
                if !self.is_receiver(place) => Some(&object.target),
            _ => None,
        }
    }

    // Steps

    pub(crate) fn reborrow_object(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        place: Place<'a>,
        loan: (Expr<'a>, &str),
    ) -> Result<Value<'a>, Unsupported> {
        let (root, lender) = (self.function.places().root(place), self.type_of(place));
        let (was_mut, is_mut) = (self.object_access(&lender)?, self.object_access(ty)?);
        if is_mut && lender.is_pinned_object() != ty.is_pinned_object() {
            return self.unsupported("pinning or unpinning a reference to a `dyn`");
        }
        if lender.is_pinned_object() && self.is_behind_shared(place) {
            return self.unsupported("a `&pin mut dyn` behind a `&`");
        }
        self.note_object(&lender);
        self.note_object(ty);

        // The last reborrow of a `&mut dyn` is that reference, so goals get no new last value.
        let is_passed_on = is_mut && !self.may_be_lent(place) && self.is_last_mention(root);
        if self.is_whole_local(place) && (is_passed_on || !was_mut) {
            return self.copy_object(variable, ty, root, is_mut);
        }
        if !was_mut {
            let (table, cursor) = self.object_words();
            self.seen_step(
                "read_dyn",
                self.local_of(variable),
                ty,
                place,
                &[table, cursor],
            )?;
            return Ok(self.value_at(place));
        }
        if self.is_behind_shared(place) {
            self.follow_wide("follow_dyn", variable, ty, place, TABLE)?;
            return Ok(self.shared_object(place));
        }
        self.lend_object(variable, ty, place, loan)
    }

    /// Whether this statement may use it up, since nothing reads it afterwards.
    pub(crate) fn is_last_mention(&self, variable: Variable<'a>) -> bool {
        let here = self.walk.point.index();
        for point in self.function.body().points() {
            if point.index() > here && self.function.mentioned_in(point).contains(&variable.get()) {
                return false;
            }
        }
        self.is_in_local(variable) && !self.is_kept_for_next_turn(variable)
    }

    /// Whether the head of any loop around this statement has it.
    fn is_kept_for_next_turn(&self, variable: Variable<'a>) -> bool {
        for target in &self.walk.targets {
            if let Target::Loop(around) = target
                && matches!(around.head.binding(variable), Some(it) if it.has_value)
            {
                return true;
            }
        }
        false
    }

    /// The scratch locals that get its table and its address.
    fn object_words(&self) -> (Expr<'a>, Expr<'a>) {
        (
            self.exprs.number(self.scratch(TABLE)),
            self.exprs.number(self.scratch(CURSOR)),
        )
    }

    fn copy_object(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        old: Variable<'a>,
        is_mut: bool,
    ) -> Result<Value<'a>, Unsupported> {
        let operand = if is_mut {
            Operand::Move(old)
        } else {
            Operand::Copy(old)
        };
        let (x, (_, value), (table, cursor)) = (
            self.exprs,
            self.argument(operand)?,
            self.object_words(),
        );
        self.setting_step(
            "copy_dyn",
            variable,
            ty,
            &[x.truth(is_mut), self.local(old), table, cursor],
        );
        Ok(value)
    }

    fn shared_object(&mut self, place: Place<'a>) -> Value<'a> {
        let (x, lender) = (self.exprs, self.value_at(place));
        Value {
            model: x.call("shared_dyn", &[lender.model]),
            typed: Typed::record(x, &[(String::from("now"), lender.typed.field(x, "old"))]),
        }
    }

    fn lend_object(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        place: Place<'a>,
        (key, name): (Expr<'a>, &str),
    ) -> Result<Value<'a>, Unsupported> {
        let (x, (is_mut, object), (table, cursor)) = (
            self.exprs,
            self.lent_object(ty)?,
            self.object_words(),
        );
        if is_mut {
            self.break_above(place)?;
        }
        let found = self.reach_slice(place)?;
        self.note_elements_lent(place, is_mut, key);
        self.setting_step(
            "lend_dyn",
            variable,
            ty,
            &[x.truth(is_mut), key, found, table, cursor],
        );
        if !is_mut {
            return Ok(self.shared_object(place));
        }

        let (lender, ghost_name, entry) = (
            self.value_at(place),
            self.assume("name"),
            self.begin_entry(name),
        );
        let model = x.call("lent_dyn", &[ghost_name, lender.model]);
        let ending = x.call("last_of_object", &[x.ends(), lender.model, model]);
        let last = self.add_unknown(entry, "new", object, ending).typed;
        let changing = |old: Typed<'a>, new: Typed<'a>| {
            Typed::record(x, &[(String::from("old"), old), (String::from("new"), new)])
        };
        self.set_value(
            place,
            Value {
                model: x.call(
                    "left_dyn",
                    &[x.apply(x.ends(), &[ghost_name]), lender.model],
                ),
                typed: changing(last, lender.typed.field(x, "new")),
            },
        );
        Ok(Value {
            model,
            typed: changing(lender.typed.field(x, "old"), last),
        })
    }

    pub(crate) fn release_object(
        &mut self,
        place: Place<'a>,
        object: &Type<'a>,
    ) -> Result<(), Unsupported> {
        let (x, ty, found) = (self.exprs, self.type_of(place), self.reach_slice(place)?);
        self.note_object(&ty);
        self.step("release_dyn", &[found]);

        let (fact, value) = (self.assume("ended"), self.value_at(place));
        let claim = self.equation(
            self.value_type(object),
            value.typed.field(x, "new"),
            value.typed.field(x, "old"),
        );
        let tagged = x.call("with_tag_of", &[value.model, x.on(fact)]);
        let entry = self.begin_entry(&format!("end-{}", self.place_name(place)));
        self.add_fact(entry, "", claim, x.along(self.decode(object, tagged)));
        Ok(())
    }

    // The table of types

    fn note_object(&mut self, pointer: &Type<'a>) {
        let number = self.type_number(pointer);
        if !self.tables.lent_objects.contains(&number) {
            self.tables.lent_objects.push(number);
        }

        let (own, is_mut) = (
            self.exprs.number(1),
            matches!(self.object_access(pointer), Ok(true)),
        );
        let entered = &mut self.row(pointer).entered;
        if is_mut && !entered.contains(&own) {
            entered.push(own);
        }
    }

    /// Its `Sequence`, with the checker's `DynLaws`.
    pub(crate) fn describe_lent_object(&mut self, ty: &Type<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        let (x, is_mut, number) = (
            self.exprs,
            self.object_access(ty).ok()?,
            self.type_number(ty),
        );
        if !self.tables.lent_objects.contains(&number) {
            return None;
        }

        let name = self.type_name(&self.at_static(ty));
        let (sequence, owns, pins) = if ty.is_pinned_object() {
            (
                x.library("a_pinned_dyn"),
                x.call("is_pinned_pointer", &[self.own_givens(), name, x.refl()]),
                self.has_pins(),
            )
        } else {
            (
                x.call("a_dyn_reference", &[x.truth(is_mut)]),
                x.call(
                    "is_pointer_to_dyn",
                    &[self.own_givens(), name, x.truth(is_mut), x.refl()],
                ),
                x.unit(),
            )
        };
        let law = x.value(&[
            ("owns", owns),
            ("pins", pins),
            ("is_reference", x.constantly(x.refl())),
            ("has_words", x.refl()),
        ]);
        Some((sequence, law))
    }
}
