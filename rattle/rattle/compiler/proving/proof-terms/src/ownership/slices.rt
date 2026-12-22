// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making an array or a slice, and reborrowing or releasing a slice.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::{Operand, Place, Rvalue, Statement, Variable};
use crate::ownership::places::{COUNT, CURSOR};
use crate::ownership::values::{Typed, Value, mut_value};
use crate::terms::expr::{Expr, Node};
use crate::terms::forms::{Form, Outline, lang_of};
use crate::terms::instances::{Instance, Type};
use crate::terms::refusals::Flaw;
use types::{Head, HeadRef, LangItem};

impl<'a> Builder<'a> {
    /// For a slice, whether it is a `&mut`.
    pub(crate) fn slice_access(&self, head: HeadRef<'a>) -> Option<bool> {
        match lang_of(head)? {
            LangItem::MutSlice => Some(true),
            LangItem::RefSlice => Some(false),
            _ => None,
        }
    }

    /// The checker's `Length`.
    pub(crate) fn checked_length(&self, length: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        match length.head {
            Head::Number(length) => Ok(x.call("fixed_length", &[x.add(Node::Number(length))])),
            Head::Parameter(index) if let Some(term) = self.function.parameter_term(index) => Ok(
                x.call("generic_length", &[x.number(term)]),
            ),
            _ => self.unsupported("an array of this length"),
        }
    }

    // Steps

    pub(crate) fn repeat_value(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        operand: Operand<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (element, written) = self.array(ty)?;
        let (x, length, (argument, value)) = (
            self.exprs,
            self.constant(written),
            self.argument(operand)?,
        );
        let (list, lemma) = match self.value_of_constant(self.own) {
            Some(_) => (x.library("list_of_copies"), x.library("decode_copies")),
            None => (x.library("replicate"), x.library("decode_repeated")),
        };
        let all = Typed::apply(x, x.apply(list, &[length]), &[value.typed]);
        let decodes = x.apply(
            lemma,
            &[self.decoder(element), x.ends(), length, value.model],
        );

        if let Operand::Move(constant) = operand
            && !matches!(self.assigned_to(constant), Some(Rvalue::Read(_)))
        {
            let (model, is) = self.repeat_constant(variable, ty, constant, (argument, value))?;
            let same = x.along(self.decode(ty, x.on(is)));
            let typed = self.after_equation(same, self.after_equation(decodes, all));
            return Ok(Value { model, typed });
        }

        self.note_copied(element);
        let step = [argument, self.checked_length(written)?];
        self.setting_step("repeat_value", variable, ty, &step);
        Ok(Value {
            model: x.call("repeated_model", &[length, value.model]),
            typed: self.after_equation(decodes, all),
        })
    }

    pub(crate) fn to_slice(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        operand: Operand<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (
            Operand::Copy(reference) | Operand::Move(reference),
            Form::Slice { is_mut, elements },
        ) = (operand, ty.form()) else {
            return self.unsupported("this coercion to a slice");
        };

        let (x, is_mut, old) = (self.exprs, *is_mut, self.binding(reference).ty);
        let Form::Reference(access, whole) = old.form() else {
            return Err(self.flawed(Flaw::IllTyped));
        };
        let length = self.array(&whole.target)?.1;
        let array = Instance::array(&elements.target, length);
        let from = Instance::reference(*access, elements.lifetime, &array);
        self.note_array_length(variable, reference, &elements.target, self.constant(length));

        let (kind, (_, value)) = (self.kind(&from), self.argument(operand)?);
        self.setting_step(
            "to_slice",
            variable,
            ty,
            &[
                x.truth(is_mut),
                self.local(reference),
                kind,
                x.number(self.scratch(COUNT)),
            ],
        );

        // The checker copies a `&` even if it is moved.
        if !is_mut && matches!(operand, Operand::Move(_)) {
            self.step("discard", &[self.local(reference)]);
        }
        Ok(if is_mut {
            self.as_new_slice(&array, value)
        } else {
            value
        })
    }

    /// It has a ghost name of its own, but goals see the array's last value.
    fn as_new_slice(&mut self, ty: &Type<'a>, array: Value<'a>) -> Value<'a> {
        let (x, ghost_name, ends_alike) = (self.exprs, self.assume("name"), self.assume("ended"));
        let now = Value {
            model: x.call("mut_now", &[array.model]),
            typed: array.typed.field(x, "old"),
        };
        let last = self.after_equation(
            x.along(self.decode(ty, x.on(ends_alike))),
            array.typed.field(x, "new"),
        );
        mut_value(x, ghost_name, now, last)
    }

    pub(crate) fn copy_slice(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        place: Place<'a>,
        loan: (Expr<'a>, &str),
    ) -> Result<Value<'a>, Unsupported> {
        let (x, slice, lender) = (
            self.exprs,
            self.function.places().root(place),
            self.type_of(place),
        );
        let Some((is_mut, element)) = self.as_slice(place, &lender) else {
            return self.reborrow_object(variable, ty, place, loan);
        };
        // Even its last use is a loan, so that goals get its length when it comes back.
        if is_mut && !self.is_behind_shared(place) {
            return self.lend_slice(variable, ty, (place, element), loan.0, loan.1);
        }
        if !is_mut && self.is_in_memory(place) {
            let locals = [
                x.number(self.scratch(COUNT)),
                x.number(self.scratch(CURSOR)),
            ];
            self.seen_step("read_slice", self.local_of(variable), ty, place, &locals)?;
            return Ok(self.value_at(place));
        }
        if is_mut && self.is_behind_shared(place) {
            self.follow_wide("follow_slice", variable, ty, place, COUNT)?;
            let old = self.value_at(place);
            return Ok(Value {
                model: x.call("mut_now", &[old.model]),
                typed: Typed::record(x, &[(String::from("now"), old.typed.field(x, "old"))]),
            });
        }
        if !self.is_whole_local(place) {
            return self.unsupported("a reborrow of a slice that is a field of a local");
        }

        let (_, value) = self.argument(Operand::Copy(slice))?;
        self.setting_step(
            "copy_slice",
            variable,
            ty,
            &[
                x.truth(is_mut),
                self.local(slice),
                x.number(self.scratch(COUNT)),
                x.number(self.scratch(CURSOR)),
            ],
        );
        Ok(value)
    }

    fn slice_type_of(&self, slice: &Type<'a>, element: &Type<'a>) -> Type<'a> {
        let outline = Outline {
            head: slice.named,
            lifetimes: slice.lifetimes.clone(),
            levels: slice.levels.clone(),
        };
        self.formed(outline, vec![element.clone()])
    }

    fn lend_slice(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        (place, element): (Place<'a>, &Type<'a>),
        key: Expr<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, is_mut) = (self.exprs, self.slice_access(ty.named) == Some(true));
        if is_mut {
            self.break_above(place)?;
        }
        let found = self.reach_slice(place)?;
        self.note_elements_lent(place, is_mut, key);

        // A shared slice's elements may have shorter lifetimes than the place's.
        let own = if is_mut {
            ty.clone()
        } else {
            self.slice_type_of(ty, element)
        };
        self.setting_step(
            "lend_slice",
            variable,
            &own,
            &[
                x.truth(is_mut),
                key,
                found,
                x.number(self.scratch(COUNT)),
                x.number(self.scratch(CURSOR)),
            ],
        );
        self.shorten_to(variable, &own, ty);

        let old = self.value_at(place);
        let now = Value {
            model: x.call("mut_now", &[old.model]),
            typed: old.typed.field(x, "old"),
        };
        let Form::Slice {
            is_mut: true,
            elements,
        } = ty.form()
        else {
            return Ok(Value {
                model: now.model,
                typed: Typed::record(x, &[(String::from("now"), now.typed)]),
            });
        };

        // An array of any length decodes as a slice's elements do.
        let array = Instance::array(&elements.target, &Instance::number(0));
        let (ghost_name, entry) = (self.assume("name"), self.begin_entry(name));
        let models = [now.model, x.apply(x.ends(), &[ghost_name])];
        let last = self.add_unknown(entry, "new", &array, x.call("as_long_as", &models));
        let keeps = x.call("keeps_length", &[self.decoder(element), x.ends()]);
        let claim = self.equally_long(element, last.typed, now.typed);
        self.add_fact(entry, "length", claim, x.apply(keeps, &models));
        let value = self.with_elements((place, element), last, x.call("made_as_long", &models));
        self.set_value(place, value);
        Ok(mut_value(x, ghost_name, now, last.typed))
    }

    pub(crate) fn reach_slice(&mut self, slice: Place<'a>) -> Result<Expr<'a>, Unsupported> {
        self.enter_reference(slice);
        self.reach(slice, 0)
    }

    /// Of an array, or of a `&mut [T]`. The proof is that the two models are equally long.
    pub(crate) fn with_elements(
        &self,
        (all, element): (Place<'a>, &Type<'a>),
        elements: Value<'a>,
        is_as_long: Expr<'a>,
    ) -> Value<'a> {
        if self.head_of(all) == Head::Array {
            return elements;
        }

        let (x, old, decoder) = (self.exprs, self.value_at(all), self.decoder(element));
        let keeps = x.call(
            "keeps_last",
            &[decoder, x.ends(), old.model, elements.model, is_as_long],
        );
        let last = self.after_equation(keeps, old.typed.field(x, "new"));
        let name = x.call("mut_name", &[old.model]);
        mut_value(x, name, elements, last)
    }

    pub(crate) fn release_slice(
        &mut self,
        slice: Place<'a>,
        element: &Type<'a>,
    ) -> Result<(), Unsupported> {
        let (x, found) = (self.exprs, self.reach_slice(slice)?);
        self.step("release_slice", &[found]);

        let (fact, value, decoder) = (
            self.assume("ended"),
            self.value_at(slice),
            self.decoder(element),
        );
        let claim = self.equation(
            x.call("ListOf", &[self.value_type(element)]),
            value.typed.field(x, "new"),
            value.typed.field(x, "old"),
        );
        let entry = self.begin_entry(&format!("end-{}", self.place_name(slice)));
        self.add_fact(
            entry,
            "",
            claim,
            x.call("slice_ends", &[decoder, x.ends(), value.model, fact]),
        );
        Ok(())
    }

    // The table of types

    /// Gives the row's `TypeInfo`, and its `as_sequence` law.
    pub(crate) fn describe_sequence(
        &mut self,
        ty: &Type<'a>,
        entered: Expr<'a>,
        info: Expr<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (x, computes) = (self.exprs, self.exprs.constantly(self.exprs.refl()));
        let (sequence, element, term, law) = if let Form::Slice { is_mut, elements } = ty.form() {
            let law = x.value(&[
                ("slices", self.has_slices()),
                ("is_slice", self.slice_law(ty, *is_mut)),
                ("has_words", x.refl()),
            ]);
            (
                if *is_mut {
                    x.library("a_mut_slice")
                } else {
                    x.library("a_shared_slice")
                },
                &elements.target,
                None,
                law,
            )
        } else if let Form::Object { object, .. } | Form::PinnedObject(object) = ty.form()
            && let Some((sequence, law)) = self.describe_lent_object(ty)
        {
            (sequence, &object.target, None, law)
        } else if let Form::Array {
            element,
            length: written,
        } = ty.form()
        {
            let (length, term) = (self.checked_length(written)?, self.mir_term(written));
            let (has_length, is_usize) = match term {
                Some(_) => (x.refl(), self.is_usize(written)?),
                None => (x.unit(), x.unit()),
            };
            let law = x.value(&[
                ("slices", self.has_slices()),
                ("is_array", computes),
                ("has_length", has_length),
                ("is_usize", is_usize),
            ]);
            (x.call("an_array", &[length]), element, term, law)
        } else {
            return Ok((info, x.unit()));
        };

        let term = match term {
            Some(index) => x.call("some", &[index]),
            None => x.library("none"),
        };
        Ok((
            x.call(
                "sequence_type",
                &[sequence, self.scheme(element), term, entered, info],
            ),
            law,
        ))
    }

    /// The MIR has a term for a length only if it makes a slice of it.
    fn mir_term(&self, length: &Type<'a>) -> Option<Expr<'a>> {
        let body = self.function.body();
        for point in body.points() {
            if let Statement::Assign(_, Rvalue::ToSlice(_, ty)) = self.function.statement(point)
                && self.function.table().head(ty) == length.head
            {
                return Some(self.exprs.number(self.term_of(ty).ok()?));
            }
        }
        None
    }

    pub(crate) fn has_slices(&self) -> Expr<'a> {
        let x = self.exprs;
        self.found_once(
            ("RattleTypes.Slice", "HasSlices"),
            &[],
            x.call(
                "slices_in",
                &[self.own_givens(), x.refl(), x.refl(), x.refl()],
            ),
        )
    }
}
