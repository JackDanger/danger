// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copying, moving, borrowing and pinning a place, and when each is allowed.

ghost {
  from Rattle.elaborate.specs.Internal.Walking use Has, HasRvalue, HasTy, HasValue, IsReady, Keeps
};

use crate::Error;
use crate::context::Copying;
use crate::context::fields::field_of;
use crate::op::{Op, Rvalue, Value};
use crate::place::{Origin, Place, Step, Use};
use crate::walk::Walk;
use base::Span;
use types::{Access, LangItem, Ty};

impl<'a> Walk<'a> {
    /// Copies or moves what is in a place.
    pub(crate) fn consume(&mut self, span: Span, place: Place) -> Value
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasValue self.new result }
    {
        let ty = self.ty_of(place);
        match self.cx.copying(ty) {
            Copying::Always => Value::Copy(place),
            Copying::By(witness) => {
                if self.cx.may_depend_on_lifetimes(ty, witness) {
                    self.push(span, Op::Requires(place, witness));
                }
                Value::Copy(place)
            }
            Copying::Never => {
                self.check_owned(span, place);
                if self.must_stay(place) {
                    self.cx.report(span, Error::MoveOutOfPinned);
                }
                self.note_unpin(span, Access::Owning, place);
                Value::Move(place)
            }
        }
    }

    pub(crate) fn borrow(&mut self, span: Span, access: Access, place: Place) -> Rvalue
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasRvalue self.new result }
    {
        match access {
            Access::Shared => {}
            Access::Unique => self.check_lendable(span, place),
            Access::Pinned => self.check_pinnable(span, place),
            Access::Owning | Access::OwningPinned => {
                let ty = self.ty_of(place);
                if self.cx.is_copy(ty) {
                    let copy = self.temporary(span, ty);
                    let value = self.consume(span, place);
                    self.assign(span, copy, Rvalue::Value(value));
                    self.note_unpin(span, access, copy);
                    return Rvalue::Borrow(access, copy);
                }
                self.check_owned(span, place);
                if access == Access::Owning && self.must_stay(place) {
                    self.cx.report(span, Error::MoveOutOfPinned);
                }
            }
        }
        self.note_unpin(span, access, place);
        Rvalue::Borrow(access, place)
    }

    /// A borrow with this type, which may be a `&pin const`.
    #[inline]
    pub(crate) fn borrow_as(&mut self, span: Span, access: Access, place: Place, ty: Ty) -> Rvalue
        requires place { Has self.old place }
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasRvalue self.new result }
    {
        if self.cx.lang_of(ty) == Some(LangItem::PinRef) {
            self.pin_shared(span, place)
        } else {
            self.borrow(span, access, place)
        }
    }

    fn pin_shared(&mut self, span: Span, place: Place) -> Rvalue
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasRvalue self.new result }
    {
        self.check_pinnable(span, place);
        self.note_unpin(span, Access::Pinned, place);
        if self.open.draft.places().is(place, Use::PinnedLater) {
            // The first phase of a `&pin mut` pins a variable, and only reads it.
            let pointee = self.ty_of(place);
            let ty = self.cx.types.reference(Access::Pinned, pointee);
            let holder = self.temporary(span, ty);
            self.push(span, Op::Reserve(holder, place));
        }
        let reference = self.borrowed(span, Access::Shared, place);
        self.construct(0, &[reference])
    }

    /// Notes the witness of `Unpin`, if there is one, for a use that pins or unpins. The borrow
    /// checker checks its lifetimes, and proofs use it.
    pub(crate) fn note_unpin(&mut self, span: Span, access: Access, place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let is_pinned = self.open.draft.places().is(place, Use::Pinned);
        let changes = match access {
            // A proof pins a variable only when it is borrowed, even one that is declared `pin`.
            Access::Pinned if self.open.draft.places().step(place).is_none() => true,
            Access::Pinned | Access::OwningPinned => !is_pinned,
            Access::Unique | Access::Owning => is_pinned,
            Access::Shared => false,
        };
        let ty = self.ty_of(place);
        if changes
            && let Some(witness) = self.cx.witness(LangItem::Unpin, ty)
        {
            self.push(span, Op::Requires(place, witness));
        }
    }

    pub(crate) fn check_lendable(&mut self, span: Span, place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        // An impl of `IndexMut` or `DerefMut` for a plain slice would get the one in a pinned slice.
        if self.must_stay(place) || self.is_in_pin_ref(place) {
            self.cx.report(span, Error::LendsPinned);
        }
    }

    /// Whether the function may move out of a place, as far as what it is behind goes.
    pub(crate) fn owns(&self, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now }
    {
        let mut current = place;
        while let Origin::Inside(parent, step) = self.open.draft.places().origin(current) {
            match step {
                Step::Element(_) => return false,
                Step::Deref if !self.cx.is_owning(self.ty_of(parent)) => return false,
                _ => current = parent,
            }
        }
        true
    }

    pub(crate) fn check_owned(&mut self, span: Span, place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        if !self.owns(place) {
            return self.cx.report(span, Error::MoveOutOfBorrowed);
        }
        let mut current = place;
        while let Origin::Inside(parent, step) = self.open.draft.places().origin(current) {
            if matches!(step, Step::Payload { .. }) && !self.open.unpacked.contains(&parent) {
                return self.cx.report(span, Error::MoveOutOfDrop);
            }
            if self.cx.has_hidden_fields(self.ty_of(parent)) {
                return self.cx.report(span, Error::MoveBesideHiddenFields);
            }
            current = parent;
        }
    }

    /// A whole variable may be pinned where it is, since the borrow checker then refuses to move
    /// it. That doesn't hold of a captured one, which another body could move.
    fn check_pinnable(&mut self, span: Span, place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        if self.open.draft.places().is(place, Use::Pinned)
            || self.is_being_dropped(place)
            || self.is_unpin(place)
        {
            return;
        }
        if self.open.draft.places().step(place).is_some() {
            self.cx.report(span, Error::NotPinned);
        } else if self.open.draft.is_captured(place) {
            self.cx.report(span, Error::PinsCaptured);
        } else {
            self.open.draft.mark(place, Use::PinnedLater);
        }
    }

    fn must_stay(&mut self, place: Place) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        self.open.draft.places().is(place, Use::Pinned) && !self.is_unpin(place)
    }

    fn is_unpin(&mut self, place: Place) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let ty = self.ty_of(place);
        self.cx.witness(LangItem::Unpin, ty).is_some()
    }

    pub(super) fn stays_pinned(&mut self, parent: Place, step: Step) -> bool
        requires parent { Has self.old parent }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let ty = self.ty_of(parent);
        let (variant, index) = match step {
            Step::Deref => {
                return matches!(
                    self.cx.access(ty),
                    Some(Access::Pinned | Access::OwningPinned)
                ) || self.is_in_pin_ref(parent);
            }
            Step::Element(_) => (0, 0),
            Step::Field(index) => (0, index),
            Step::Payload { variant, index } => (variant, index),
        };
        if !self.open.draft.places().is(parent, Use::Pinned) {
            return false;
        }
        let Some(definition) = self.cx.definition(ty) else {
            return true;
        };
        let Some(field) = field_of(definition, variant, index) else {
            self.cx.wrong_shape();
            return false;
        };
        field.is_pinned()
    }

    pub(crate) fn is_in_pin_ref(&self, reference: Place) -> bool
        requires reference { Has self.now reference }
        requires known { IsReady self.now }
    {
        match self.open.draft.places().origin(reference) {
            Origin::Inside(whole, _) => {
                self.cx.lang_of(self.ty_of(whole)) == Some(LangItem::PinRef)
            }
            Origin::Variable(_) => false,
        }
    }
}
