// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic function that reaches a field of type `T::Item` has to know that its struct has a layout.
//!
//! It aborts on entry unless each local has one, so an empty array of that struct says so.

ghost { from Rattle.elaborate.specs.Internal.Emitting use CanEmit, Continues };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasTy, HasTys };

use super::Emitter;
use crate::context::Context;
use crate::place::{Origin, Place};
use base::SmallVec;
use body::{Declaration, Home, Site};
use types::{Head, LangItem, Ty};
use walk::{Preorder, Seen};

impl Emitter {
    pub(super) fn declare_layouts(&mut self, cx: &mut Context<'_>)
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let (mut declared, mut held) = (SmallVec::<Ty>::new(), Preorder::empty());
        for index in 0..self.draft.places().len() {
            let place = self.draft.places().at(index);
            let inferred = self.draft.places().ty(place);
            if !matches!(self.draft.places().origin(place), Origin::Inside(..)) {
                held.push(inferred);
                if is_slice(cx, inferred) && self.is_parameter(place) {
                    held.enter(cx.types.children(inferred));
                }
            } else if may_take_parts(cx, inferred) && !declared.as_slice().contains(&inferred) {
                declared.push(inferred);
                self.declare_layout(cx, inferred);
            }
        }
        self.declare_copied(cx, held);
    }

    /// A proof that a type is `Copy` reaches all that it holds. These types have layouts, so those do too.
    fn declare_copied(&mut self, cx: &mut Context<'_>, mut held: Preorder<Ty>)
        requires known { CanEmit self.old cx.old.types × HasTys cx.old.types held }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        // A type may hold ever larger ones.
        let (mut seen, mut left) = (Seen::new(), limits::MAX_COPIED_TYPES);
        while let Some(ty) = held.next() {
            if left > 0 && is_generic_data(cx, ty) && seen.is_new(ty) && cx.is_copy(ty) {
                left -= 1;
                add_fields(cx, ty, &mut held);
                if may_take_parts(cx, ty) && !self.has_place_of(ty) {
                    self.declare_layout(cx, ty);
                }
            }
        }
    }

    fn is_parameter(&self, place: Place) -> bool {
        for it in self.parameters().as_slice() {
            if it.place == place {
                return true;
            }
        }
        false
    }

    fn has_place_of(&self, ty: Ty) -> bool {
        let places = self.draft.places();
        for index in 0..places.len() {
            if places.ty(places.at(index)) == ty {
                return true;
            }
        }
        false
    }

    fn declare_layout(&mut self, cx: &mut Context<'_>, inferred: Ty)
        requires known { CanEmit self.old cx.old.types × HasTy cx.old.types inferred }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let element = self.ty(cx, inferred);
        let length = cx.memory.writer.make(Head::Number(0), &[]);
        let array = cx.memory.writer.make(Head::Array, &[element, length]);
        let ty = self.builder.mention(array);
        self.add_variable(Declaration {
            site: Site::at(self.span),
            ty,
            is_mutable: false,
            is_pinned: false,
            home: Home::InLocal,
        });
    }
}

fn may_take_parts(cx: &Context<'_>, ty: Ty) -> bool
    requires known { HasTy cx.now.types ty }
{
    let Head::Named(id) = cx.types.head(ty) else {
        return false;
    };
    matches!(cx.types.find(id), Some(item) if item.may_take_parts())
}

fn is_slice(cx: &Context<'_>, ty: Ty) -> bool
    requires known { HasTy cx.now.types ty }
{
    matches!(cx.lang_of(ty), Some(LangItem::RefSlice | LangItem::MutSlice))
}

fn is_generic_data(cx: &Context<'_>, ty: Ty) -> bool
    requires known { HasTy cx.now.types ty }
{
    matches!(cx.types.head(ty), Head::Named(_) | Head::Tuple | Head::Array)
        && !cx.types.children(ty).is_empty()
}

fn add_fields(cx: &mut Context<'_>, ty: Ty, held: &mut Preorder<Ty>)
    requires known { HasTy cx.old.types ty × HasTys cx.old.types held.old }
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types held.new }
{
    for variant in 0..cx.variant_count(ty) {
        let fields = cx.fields(ty, variant);
        held.enter(fields.as_slice());
    }
}
