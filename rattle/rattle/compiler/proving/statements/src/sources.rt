// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each form of type: what a clause sees of it, and its `SourceType` in the logic.

use crate::data::early_values;
use crate::names::{Library, logic, quote_id};
use crate::scope::{Arguments, Form, Region, Shape, Sort, Value, is_data};
use crate::terms::{Selection, Terms};
use crate::writing::{Draft, draft, draft_list, source, value_type_in, value_types};
use crate::{Error, Feature, Flaw};
use antt::Term;
use base::ItemId;
use types::{Access, DataRef, FloatTy, Head, HeadRef, IntTy, Scalar};

impl<'a> Terms<'a> {
    pub(crate) fn draft_value_type(
        &mut self,
        ty: &Value<'a>,
        early: Option<&'a str>,
    ) -> Result<Draft<'a>, Error> {
        Ok(match ty.form() {
            Form::Variable(_) if self.slot_beside(ty, Sort::AnyDyn).is_some() => draft(logic(
                "DynValue",
            )),
            Form::Variable(slot) if !ty.others().is_empty() => self.draft_family_type(
                slot,
                ty.others(),
                false,
            ),
            Form::Variable(slot) if self.opened_slot(slot.index).is_some() => draft(logic(
                "DynValue",
            )),
            Form::Variable(slot) if self.has_sources() || self.is_picked_type(ty) => draft(
                Term::project(self.variable(slot), "Value"),
            ),
            Form::Variable(slot) => draft(self.variable(slot)),
            Form::Assumed(_) => return Err(Error::IllFormed(Flaw::WitnessAsType)),

            Form::Reference(Access::Shared, target) => draft(logic("RefValue")).apply(value_type_in(
                target, early,
            )),
            Form::Reference(Access::Unique | Access::Pinned, target) => draft(logic(
                "MutValue",
            )).apply(value_type_in(target, early)),
            Form::Reference(Access::Owning | Access::OwningPinned, target) => value_type_in(
                target, early,
            ),
            Form::Array(element, _) => draft(logic("ListOf")).apply(value_type_in(element, early)),
            Form::Function { .. } => draft(logic("CodeValue")),
            Form::Binding(_, given) => value_type_in(given, early),
            Form::Tuple(_) => draft(logic("TupleOf")).apply(draft_list(value_types(
                &ty.arguments().values,
                early,
            ))),

            Form::Other(HeadRef::Named(it)) => self.draft_values_of_named(
                *it,
                &ty.arguments(),
                early,
            )?,
            Form::Other(HeadRef::Plain(Head::Scalar(scalar))) => draft(scalar_value(*scalar)),
            Form::Other(HeadRef::Plain(Head::Never)) => draft(logic("⊤")),
            Form::Other(HeadRef::Plain(Head::Pointer { .. })) => draft(logic("PointerValue")),
            Form::Other(HeadRef::Plain(Head::Dyn)) => draft(logic("DynValue")),
            _ => return Err(unsupported(ty.shape())),
        })
    }

    fn draft_values_of_named(
        &mut self,
        ty: DataRef<'a>,
        at: &Arguments<'a>,
        early: Option<&'a str>,
    ) -> Result<Draft<'a>, Error> {
        let item = ty.item();
        if !is_data(item) {
            return self.draft_cite(Library::Contracts, item, "Value", at, Selection::Values);
        }

        let is_early = early.is_some_and(|krate| krate == item.krate());
        let (values, held) = if is_early {
            early_values(ty, &at.levels, &self.described)
        } else {
            let values = Library::Contracts.cite(item, "Value");
            (crate::at_levels(values, &at.levels), Vec::new())
        };
        let mut declared = draft(values);
        for argument in &self.scope.type_arguments(ty, at)? {
            declared = declared.apply(value_type_in(argument, early));
        }
        for parameter in held {
            declared = declared.apply(parameter);
        }
        Ok(declared)
    }

    pub(crate) fn draft_source(&mut self, ty: &Value<'a>) -> Result<Draft<'a>, Error> {
        Ok(match ty.form() {
            Form::Variable(_) if self.slot_beside(ty, Sort::AnyDyn).is_some() =>
                self.draft_dyn_source(ty)?,
            Form::Variable(slot) if !ty.others().is_empty() && self.is_erasing =>
                self.draft_erasing_family(slot, ty.others()),
            Form::Variable(slot) if !ty.others().is_empty() => self.draft_family_type(
                slot,
                ty.others(),
                true,
            ),
            Form::Variable(slot) if !ty.regions().is_empty() => draft(self.source_at(
                slot,
                ty.regions(),
            )),
            Form::Variable(slot) => draft(self.variable(slot)),
            Form::Assumed(_) => return Err(Error::IllFormed(Flaw::WitnessAsType)),

            Form::Reference(Access::Shared, target) => draft(logic("ref_source"))
                .apply(self.only_lifetime(ty))
                .apply(source(target)),
            Form::Reference(Access::Unique, target) => draft(logic("mut_source"))
                .apply(self.only_lifetime(ty))
                .apply(source(target)),
            Form::Reference(Access::Pinned, target) => draft(logic("pin_source"))
                .apply(self.only_lifetime(ty))
                .apply(source(target)),
            Form::Reference(Access::Owning | Access::OwningPinned, target) => source(target),
            Form::Array(element, length) => draft(logic("array_source"))
                .apply(source(element))
                .apply(self.constant(length)),
            Form::Function { binds, .. } => self.draft_function_source(*binds, ty),
            Form::Binding(_, given) => {
                let value = self.scope.value_of_binding(given, ty.regions())?;
                self.draft_by_lifetimes(&value)?
            }
            Form::Tuple(_) => {
                let mut fields = Vec::new();
                for field in &ty.arguments().values {
                    fields.push(source(field));
                }
                draft(logic("tuple_source"))
                    .apply(quote_id(tuple_id(fields.len())))
                    .apply(draft_list(fields))
            }

            Form::Other(HeadRef::Named(it)) => {
                let selection = if is_data(it.item()) {
                    Selection::Identity
                } else {
                    Selection::All
                };
                let mut at = ty.arguments();
                if !it.inner_parts().is_empty() {
                    self.scope.check_inner_types(*it, &at)?;
                    self.scope.fit_witnesses(it.item(), &mut at)?;
                } else if at.values.iter().any(|it| it.as_impl().is_some()) && ty.needs_erasing() {
                    // Its name has each witness's MIR, which then doesn't compute to one without lifetimes.
                    self.scope.fit_witnesses(it.item(), &mut at)?;
                }
                if it.get().takes_given() && !self.lacks_members(&at) {
                    return self.draft_given_source(*it, &at);
                }
                self.draft_cite(Library::Contracts, it.item(), "source", &at, selection)?
            }
            Form::Other(HeadRef::Plain(Head::Scalar(scalar))) => draft(self.scalar_source(*scalar)),
            Form::Other(HeadRef::Plain(Head::Never)) => draft(logic("never_source")).apply(quote_id(
                never_id(),
            )),
            Form::Other(HeadRef::Plain(Head::Pointer { .. })) => draft(logic(
                "pointer_source",
            )).apply(logic("raw_pointer")),
            Form::Other(HeadRef::Plain(Head::Dyn)) => self.draft_dyn_source(ty)?,
            _ => return Err(unsupported(ty.shape())),
        })
    }

    pub(crate) fn only_lifetime(&self, ty: &Value<'a>) -> Result<Term, Error> {
        self.lifetime(ty.regions().first().copied().unwrap_or(Region::Static))
    }

    fn scalar_source(&self, scalar: Scalar) -> Term {
        match scalar {
            Scalar::Unit => logic("unit_source"),
            Scalar::Bool => logic("bool_source"),
            Scalar::Char => logic("char_source"),
            Scalar::Int(int) if int.is_signed() => logic("signed_source").apply(self.int_type(int)),
            Scalar::Int(int) => logic("unsigned_source").apply(self.int_type(int)),
            Scalar::Float(format) => logic("float_source").apply(logic("plain_float").apply(
                format_of(format),
            )),
            Scalar::MaybeNan(format) => logic("float_source").apply(logic("or_nan").apply(format_of(
                format,
            ))),
        }
    }

    fn int_type(&self, int: IntTy) -> Term {
        logic(match int {
            IntTy::Usize => return logic("unsigned_word").apply(self.target()),
            IntTy::Isize => return logic("signed_word").apply(self.target()),
            IntTy::U128 => return quote::constructor("u128"),
            IntTy::I128 => return quote::constructor("i128"),
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
        })
    }

    fn target(&self) -> Term {
        Term::project(Term::Local(self.declarations), "target")
    }
}

/// The most fields that the logic's `TupleOf` makes a flat product of.
pub const MAX_FLAT_FIELDS: usize = 12;

/// The projections that lead from a tuple's value to one of its fields.
pub fn tuple_path(index: usize, length: usize) -> Vec<String> {
    if length == 1 {
        return Vec::new();
    }
    if length <= MAX_FLAT_FIELDS {
        return vec![format!("{index}")];
    }

    let mut path = vec![String::from("fields")];
    for _ in 0..index {
        path.push(String::from("1"));
    }
    if index.saturating_add(1) < length {
        path.push(String::from("0"));
    }
    path
}

/// Lowering picks these ids too. If the two differed, no proof could use such a value.
pub fn tuple_id(arity: usize) -> ItemId {
    let mut id = ItemId::root("{tuple}");
    for _ in 0..arity {
        id = id.child("_");
    }
    id
}

/// That of a `dyn`'s table for so many bounds.
pub fn bundle_id(count: usize) -> ItemId {
    let mut id = ItemId::root("{bundle}");
    for _ in 0..count {
        id = id.child("_");
    }
    id
}

pub fn never_id() -> ItemId {
    ItemId::root("{never}")
}

fn scalar_value(scalar: Scalar) -> Term {
    logic(match scalar {
        Scalar::Unit => "⊤",
        Scalar::Bool => "Bool",
        Scalar::Char => "ℕ",
        Scalar::Int(int) if int.is_signed() => "ℤ",
        Scalar::Int(_) => "ℕ",
        Scalar::Float(_) | Scalar::MaybeNan(_) => "Float",
    })
}

fn format_of(format: FloatTy) -> Term {
    logic(match format {
        FloatTy::Binary32 => "binary32",
        FloatTy::Binary64 => "binary64",
    })
}

fn unsupported(shape: Shape) -> Error {
    Error::Unsupported(match shape {
        Shape::Built(Head::Closure(_)) => Feature::Closure,
        _ => Feature::OtherType,
    })
}
