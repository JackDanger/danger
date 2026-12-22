// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async` block that awaits a future which it captured.
//!
//! Its first poll gives each capture a variable. That empties the field of their struct, and the future
//! is then polled there, where it would otherwise need as much room again.

ghost { from Rattle.elaborate.specs.Internal.Drafting use Has };
ghost { from Rattle.elaborate.specs.Internal.Emitting use CanEmit, Continues };
ghost { from Rattle.elaborate.specs.Internal.Output use WroteVariable };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::Context;
use crate::emit::Emitter;
use crate::emit::in_place::is_invariant;
use crate::frame::guess_size;
use crate::op::Value;
use crate::place::{Place, Use};
use body::{Declaration, Home, Operand, Site, Statement, Variable};
use limits::MAX_BYTES_BESIDE_FUTURE;
use types::Ty;

impl Emitter {
    /// The capture that is worth it, if this parameter has a block's captures.
    pub(super) fn captured_future(&mut self, cx: &mut Context<'_>, captures: Place) -> Option<Place>
        requires captures { Has self.old.draft captures }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new × IfSome result (Has self.new.draft) }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        if cx.block_output.is_none() || !self.draft.places().is(captures, Use::Split) {
            return None;
        }
        let (mut future, mut others) = (None, 0u32);
        for &capture in self.draft.places().children(captures).as_slice() {
            // A new variable could be given a shorter lifetime than the capture has.
            let own = self.draft.places().ty(capture);
            if self.draft.places().is_changed(capture) && !is_invariant(cx, own) {
                return None;
            }
            let size = guess_size(cx, own);
            if future.is_none() && size > MAX_BYTES_BESIDE_FUTURE {
                future = Some(capture);
            } else {
                others = others.saturating_add(size);
            }
        }
        let only = future?;
        let inferred = self.draft.places().ty(only);
        let ty = self.ty(cx, inferred);
        if others <= MAX_BYTES_BESIDE_FUTURE
            && self.draft.places().is(only, Use::Moved)
            && is_invariant(cx, inferred)
            && self.awaits_one(cx, ty)
        {
            Some(only)
        } else {
            None
        }
    }

    fn awaits_one(&mut self, cx: &mut Context<'_>, ty: Ty) -> bool
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        for index in 0..self.draft.places().len() {
            let place = self.draft.places().at(index);
            if self.draft.places().is(place, Use::Awaited)
                && self.ty(cx, self.draft.places().ty(place)) == ty
            {
                return true;
            }
        }
        false
    }

    pub(super) fn take_captures_apart(
        &mut self,
        cx: &mut Context<'_>,
        captures: Place,
        incoming: Variable,
        future: Place,
    )
        requires places { Has self.old.draft captures × Has self.old.draft future }
        requires known { CanEmit self.old cx.old.types × WroteVariable self.old.builder incoming }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let ty = self.ty(cx, self.draft.places().ty(future));
        self.note_taken_apart(captures, future, ty);
        self.bind_as_place(captures, incoming);

        // Nothing is written before the future, so a backend needn't copy that aside.
        for &capture in self.draft.places().children(captures).as_slice() {
            if capture != future {
                let taken = self.in_variable(cx, Value::Move(capture));
                self.bind_as_place(capture, taken);
            }
        }
        self.house_capture(cx, future);
        self.house_all_but(cx, captures, future);
    }

    fn house_all_but(&mut self, cx: &mut Context<'_>, captures: Place, future: Place)
        requires captures { Has self.old.draft captures }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        for &capture in self.draft.places().children(captures).as_slice() {
            if capture != future {
                self.house_capture(cx, capture);
            }
        }
    }

    /// Its uses go through a place, even if the variable is in a local.
    fn bind_as_place(&mut self, place: Place, variable: Variable)
        requires { Has self.old.draft place × WroteVariable self.old.builder variable }
        ensures { Continues self.old self.new }
    {
        self.bind(place, variable, Home::InFrame);
    }

    fn note_taken_apart(&mut self, captures: Place, future: Place, ty: Ty)
        ensures { self.new ≡ record self.old { slots = self.new.slots } }
    {
        self.slots.take_apart(captures, future, ty);
    }

    fn house_capture(&mut self, cx: &mut Context<'_>, capture: Place)
        requires capture { Has self.old.draft capture }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let taken = self.in_variable(cx, Value::Move(capture));
        let (ty, index) = (
            self.ty(cx, self.draft.places().ty(capture)),
            self.in_scope.len(),
        );
        let variable = self.add_variable(Declaration {
            site: Site::at(self.span),
            ty,
            is_mutable: true,
            is_pinned: false,
            home: Home::InFrame,
        });
        self.bind(capture, variable, Home::InFrame);
        self.add_resident(cx, capture, variable, ty, index);
        let target = self.place(cx, capture);
        self.push(Statement::Write(target, Operand::Move(taken)));
    }
}
