// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The logic's `Model` of a value that the compiler computed.

use antt::Term;
use base::ItemId;
use mir::{Constant, Constants, Declaration, PackedDeclaration, Static, Ty};
use quote::{quote_index, quote_ty, quote_wide};
use statements::{Form, Library, Scope, Summaries, Value, list, logic, take_from, tuple_id};
use std::collections::{BTreeMap, BTreeSet};
use types::{Access, ClosedItems, DataRef, Head, HeadRef, KindRef, LangItem, Origin, ProofView};

/// The proof of a table's static has a term for each.
const MAX_READ_AGGREGATES: usize = 256;

#[derive(Clone, Copy)]
pub struct Values<'a> {
    pub items: ClosedItems<'a>,
    pub summaries: &'a Summaries,
    pub unstated: &'a BTreeSet<ItemId>,
    pub statics: &'a BTreeMap<ItemId, PackedDeclaration>,
}

#[derive(Clone, Copy)]
pub enum Layout {
    Array,
    Slice,
    Fields(ItemId),
}

/// The last two have how many parts they are made of.
#[derive(Clone, Copy)]
enum Part {
    Scalar(Ty, u128),
    OneInteger(Ty, u128),
    Elements(usize),
    Variant(u32, usize),
}

impl<'a> Values<'a> {
    pub fn value_in(self, id: ItemId) -> Option<Constant<'a>> {
        let Static { initial, .. } = self.find(id)?;
        Some(initial)
    }

    /// Of a plain value, which is in that static.
    pub fn model(self, id: ItemId, value: &Constant<'a>) -> Option<Term> {
        let (whole, mut models) = (value.parts().next()?, Vec::new());
        for part in self.parts_of(id, whole)?.iter().rev() {
            let model = match *part {
                Part::Scalar(ty, bits) => logic("constant_scalar")
                    .apply(quote_ty(ty))
                    .apply(quote_wide(bits)),
                Part::OneInteger(ty, bits) => logic("constant_integer")
                    .apply(quote_ty(ty))
                    .apply(quote_wide(bits)),
                Part::Elements(count) => logic("constant_elements").apply(last(&mut models, count)),
                Part::Variant(variant, count) => logic("constant_variant")
                    .apply(quote_index(variant))
                    .apply(last(&mut models, count)),
            };
            models.push(model);
        }
        models.pop()
    }

    /// Each comes before its own parts, which are in reverse. There are none if they are too many.
    fn parts_of(self, id: ItemId, value: Constant<'a>) -> Option<Vec<Part>> {
        let (mut parts, mut pending) = (Vec::new(), vec![(id, value)]);
        let mut allowed = limits::MAX_PROVED_ELEMENTS;
        while let Some((within, constant)) = pending.pop() {
            if part_count(&constant) == 0 {
                allowed = allowed.checked_sub(1)?;
            }

            match constant {
                Constant::Scalar(ty, bits) if is_plain(ty, bits) => {
                    parts.push(Part::Scalar(ty, bits))
                }
                Constant::Static(target, 0) => {
                    pending.push((target, self.value_in(target)?));
                }
                Constant::Aggregate(ty, variant, mut fields) => {
                    match self.layout(within, ty)? {
                        Layout::Array => parts.push(Part::Elements(fields.len())),
                        Layout::Fields(data) if self.summaries.is_one_integer(data) => {
                            let (ty, bits) = only_integer(&mut fields)?;
                            parts.push(Part::OneInteger(ty, bits));
                        }
                        Layout::Fields(_) => parts.push(Part::Variant(variant, fields.len())),
                        Layout::Slice => {
                            let start = self.whole_array(fields.next()?, fields.next()?)?;
                            pending.push((within, Constant::Static(start, 0)));
                        }
                    }
                    for field in fields {
                        pending.push((within, field));
                    }
                }
                Constant::Repeat(_, count, element) if count <= allowed as u64 => {
                    parts.push(Part::Elements(count as usize));
                    for _ in 0..count {
                        pending.push((within, element.get()));
                    }
                }
                _ => return None,
            }
        }
        Some(parts)
    }

    fn find(self, id: ItemId) -> Option<Static<'a>> {
        match self.statics.get(&id)?.get() {
            Declaration::Static(it) => Some(it),
            _ => None,
        }
    }

    /// The static that a slice is all of.
    fn whole_array(self, start: Constant<'a>, length: Constant<'a>) -> Option<ItemId> {
        let (Constant::Static(id, 0), Constant::Scalar(_, count)) = (start, length) else {
            return None;
        };
        match &self.find(id)?.initial {
            Constant::Aggregate(ty, _, elements)
                if elements.len() as u128 == count
                    && matches!(self.layout(id, *ty), Some(Layout::Array)) => Some(id),
            Constant::Repeat(_, own, _) if *own as u128 == count => Some(id),
            _ => None,
        }
    }

    /// Whether a table's static can be proved to hold this value, which has a model. So far it may have no
    /// invariant but a string's, and no type with further levels.
    pub fn is_readable(self, id: ItemId) -> bool {
        self.check_readable(id).is_some()
    }

    fn check_readable(self, id: ItemId) -> Option<()> {
        let (mut pending, mut allowed) = (vec![(id, self.value_in(id)?)], MAX_READ_AGGREGATES);
        while let Some((within, constant)) = pending.pop() {
            match constant {
                Constant::Static(target, _) => pending.push((target, self.value_in(target)?)),
                Constant::Repeat(_, _, element) => pending.push((within, element.get())),
                Constant::Aggregate(ty, _, parts) => {
                    allowed = allowed.checked_sub(1)?;
                    if let Layout::Fields(data) = self.layout(within, ty)?
                        && data != tuple_id(parts.len())
                        && !self.has_any_value(data)?
                    {
                        return None;
                    }
                    for part in parts {
                        pending.push((within, part));
                    }
                }
                _ => {}
            }
        }
        Some(())
    }

    fn has_any_value(self, data: ItemId) -> Option<bool> {
        let item = self.items.find(data)?;
        let is_free = self.summaries.of_type(data).is_none()
            || self.is_string(data)
            || data == crate::duration_id();
        Some(is_free && item.generics().levels().is_empty())
    }

    /// The test of which integers a struct of one may hold, if its crate exports that.
    pub fn integers_of(self, data: ItemId) -> Option<Term> {
        if !self.summaries.is_one_integer(data) {
            return None;
        }
        Some(Library::Specs.cite(self.items.find(data)?.path(), "integers"))
    }

    /// Of an aggregate in that static.
    pub fn layout(self, within: ItemId, ty: Ty) -> Option<Layout> {
        let (Ty::Term(index), Static { mut terms, .. }) = (ty, self.find(within)?) else {
            return None;
        };
        match terms.nth(index as usize)? {
            mir::Term::FixedArray(..) | mir::Term::Array(..) => Some(Layout::Array),
            mir::Term::Named(id, _) if self.items.get().lang(LangItem::RefSlice) == Some(id) =>
                Some(Layout::Slice),
            mir::Term::Named(id, _) => Some(Layout::Fields(id)),
            _ => None,
        }
    }

    /// The same, if the value is plain as this type. Then it is made of scalars, arrays, types that are just
    /// their fields or one integer, and shared references to whole statics.
    pub fn model_as<'t>(
        self,
        scope: &mut Scope<'t>,
        ty: Value<'t>,
        id: ItemId,
        value: &Constant<'a>,
    ) -> Option<Term> {
        // A value that has a model is finite.
        let (model, mut pending) = (
            self.model(id, value)?,
            vec![(ty, id, value.parts().next()?)],
        );
        while let Some((ty, within, constant)) = pending.pop() {
            match constant {
                Constant::Scalar(..)
                    if matches!(ty.form(), Form::Other(HeadRef::Plain(Head::Scalar(_)))) => {}
                Constant::Static(target, 0) => {
                    let Form::Reference(Access::Shared, referent) = ty.form() else {
                        return None;
                    };
                    pending.push((referent.clone(), target, self.value_in(target)?));
                }
                Constant::Aggregate(of, variant, fields) => pending.append(&mut self.typed_parts(
                    scope,
                    &ty,
                    (within, self.layout(within, of)?),
                    variant,
                    fields,
                )?),
                Constant::Repeat(_, count, it)
                    if let Form::Array(element, length) = ty.form()
                        && is_number(length, count as usize) => {
                    pending.push((element.clone(), within, it.get()));
                }
                _ => return None,
            }
        }
        Some(model)
    }

    /// An aggregate's parts, each with its type and its static.
    fn typed_parts<'t>(
        self,
        scope: &mut Scope<'t>,
        ty: &Value<'t>,
        (within, layout): (ItemId, Layout),
        variant: u32,
        mut fields: Constants<'a>,
    ) -> Option<Vec<(Value<'t>, ItemId, Constant<'a>)>> {
        let (at, mut parts) = (ty.arguments(), Vec::new());
        match (ty.form(), layout) {
            (Form::Array(element, length), Layout::Array) if is_number(length, fields.len()) => {
                for field in fields {
                    parts.push((element.clone(), within, field));
                }
            }
            (Form::Tuple(_), Layout::Fields(id)) if id == tuple_id(at.values.len()) => {
                for field in &at.values {
                    parts.push((field.clone(), within, fields.next()?));
                }
            }
            (Form::Other(HeadRef::Named(data)), Layout::Slice)
                if data.item().lang() == Some(LangItem::RefSlice) => {
                let array = self.whole_array(fields.next()?, fields.next()?)?;
                let ty = at.values.first()?;
                match self.value_in(array)? {
                    Constant::Aggregate(_, _, elements) => {
                        for element in elements {
                            parts.push((ty.clone(), array, element));
                        }
                    }
                    Constant::Repeat(_, _, it) => parts.push((ty.clone(), array, it.get())),
                    _ => return None,
                }
            }
            (_, Layout::Fields(id)) if self.summaries.is_one_integer(id) => {}
            (Form::Other(HeadRef::Named(data)), Layout::Fields(id))
                if id == data.id() && self.is_its_fields(*data) => {
                for field in &data.variants().get(variant as usize)?.1 {
                    parts.push((scope.evaluate(*field, &at).ok()?, within, fields.next()?));
                }
                for private in fields {
                    self.check_private(within, private)?;
                }
            }
            _ => return None,
        }
        Some(parts)
    }

    /// Without its type, a pointer can't be told from a reference, unless it is a string's.
    fn check_private(self, within: ItemId, field: Constant<'a>) -> Option<()> {
        let mut pending = vec![field];
        while let Some(constant) = pending.pop() {
            match constant {
                Constant::Scalar(..) => {}
                Constant::Repeat(_, _, element) => pending.push(element.get()),
                Constant::Aggregate(ty, _, parts) => match self.layout(within, ty)? {
                    Layout::Fields(id) if self.is_string(id) => {}
                    Layout::Fields(id) if self.summaries.is_one_integer(id) => {}
                    Layout::Fields(id) if self.is_plain_data(id, parts.len()) => {
                        pending.extend(parts)
                    }
                    Layout::Array => pending.extend(parts),
                    _ => return None,
                },
                _ => return None,
            }
        }
        Some(())
    }

    pub(crate) fn is_string(self, id: ItemId) -> bool {
        let items = self.items.get();
        items.lang(LangItem::RefStr) == Some(id) || items.lang(LangItem::RefCStr) == Some(id)
    }

    fn is_plain_data(self, id: ItemId, field_count: usize) -> bool {
        match self.items.find(id).map(|it| it.kind()) {
            Some(KindRef::Type(it)) => self.is_its_fields(it),
            _ => id == tuple_id(field_count),
        }
    }

    /// A recursive type isn't, since reading its model doesn't compute.
    fn is_its_fields(self, data: DataRef<'_>) -> bool {
        data.get().proof_view() != ProofView::Custom
            && data.get().origin() == Origin::Written
            && statements::has_ownership(data.item())
            && !statements::has_recursive_reader(self.summaries, data)
            && !self.unstated.contains(&data.id())
    }
}

fn part_count(constant: &Constant<'_>) -> u64 {
    match constant {
        Constant::Aggregate(_, _, fields) => fields.len() as u64,
        Constant::Repeat(_, count, _) => *count,
        _ => 0,
    }
}

/// Takes a struct's fields, if they are one integer that is the same on every target.
fn only_integer(fields: &mut Constants<'_>) -> Option<(Ty, u128)> {
    match (fields.next()?, fields.next()) {
        (Constant::Scalar(ty, bits), None)
            if matches!(ty, Ty::Int(_) | Ty::Usize | Ty::Isize) && is_plain(ty, bits) => Some((
            ty, bits,
        )),
        _ => None,
    }
}

fn is_number(value: &Value<'_>, number: usize) -> bool {
    matches!(value.form(), Form::Other(HeadRef::Plain(Head::Number(it))) if *it == number as u64)
}

/// MIR doesn't say whether an `isize` with 32 significant bits is negative.
fn is_plain(ty: Ty, bits: u128) -> bool {
    match ty {
        Ty::RawPointer | Ty::NonNull | Ty::Term(_) => false,
        Ty::Isize => bits >> 31 != 1,
        _ => true,
    }
}

fn last(models: &mut Vec<Term>, count: usize) -> Term {
    let first = models.len().saturating_sub(count);
    list(take_from(models, first))
}
