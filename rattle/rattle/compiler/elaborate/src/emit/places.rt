// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A draft's places and types, as the typed body has them.

ghost { from Rattle.elaborate.specs.Internal.Drafting use Has, HasStep };
ghost { from Rattle.elaborate.specs.Internal.Output use WrotePlace, WroteType, WroteVariable };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasTy };
ghost { from RattleLemmas.Options use IfSome };

use crate::Flaw;
use crate::context::Context;
use crate::emit::Emitter;
use crate::place::{Origin, Place, Step};
use base::SmallVec;
use body::Variable;
use types::{Head, Ty};

impl Emitter {
    ghost { from Rattle.elaborate.specs.Internal.Emitting use CanEmit, Continues };

    pub(super) fn is_declared(&self, place: Place) -> bool
        requires { Has self.now.draft place }
    {
        self.places[self.draft.places().root(place).index()].is_some()
    }

    #[inline(always)]
    pub(super) fn place(&mut self, cx: &mut Context<'_>, place: Place) -> body::Place
        requires place { Has self.old.draft place }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types × WrotePlace self.new.builder result }
    {
        match self.places[place.index()] {
            Some(done) => done,
            None => self.new_place(cx, place),
        }
    }

    fn new_place(&mut self, cx: &mut Context<'_>, place: Place) -> body::Place
        requires place { Has self.old.draft place }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types × WrotePlace self.new.builder result }
    {
        if let Origin::Inside(parent, step) = self.draft.places().origin(place)
            && let Some(whole) = self.places[parent.index()]
        {
            return self.new_part(cx, place, parent, step, whole);
        }

        let (mut current, mut missing) = (place, SmallVec::new());
        while self.places[current.index()].is_none()
            && let Origin::Inside(parent, step) = self.draft.places().origin(current)
        {
            missing.push((current, parent, step));
            current = parent;
        }

        let mut done = match self.places[current.index()] {
            Some(it) => it,
            None => {
                let stand_in = self.undeclared(cx, current);
                self.builder.place_of(stand_in)
            }
        };
        while let Some((part, parent, step)) = missing.pop() {
            done = self.new_part(cx, part, parent, step, done);
        }
        done
    }

    /// `whole` is what the parent was written as.
    fn new_part(
        &mut self,
        cx: &mut Context<'_>,
        place: Place,
        parent: Place,
        step: Step,
        whole: body::Place,
    ) -> body::Place
        requires place {
            Has self.old.draft place × Has self.old.draft parent × HasStep self.old.draft step
        }
        requires whole { WrotePlace self.old.builder whole }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types × WrotePlace self.new.builder result }
    {
        let next = match step {
            Step::Deref
                if matches!(
                    cx.types.head(self.draft.places().ty(parent)),
                    Head::Named(_)
                ) => {
                return whole;
            }
            Step::Deref => body::Step::Deref,
            Step::Field(index) => body::Step::Field(index),
            Step::Payload { variant, index } => body::Step::Payload { variant, index },
            Step::Element(index) => body::Step::Element(self.index(cx, index)),
        };
        let ty = self.ty(cx, self.draft.places().ty(place));
        let part = self.builder.step(whole, next, ty);
        self.places[place.index()] = Some(part);
        part
    }

    pub(super) fn index(&mut self, cx: &mut Context<'_>, place: Place) -> Variable
        requires place { Has self.old.draft place }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
        ensures wrote { WroteVariable self.new.builder result }
    {
        match self.in_local(place) {
            Some(variable) => variable,
            None => self.undeclared(cx, place),
        }
    }

    /// Refuses the body, and gives a stand-in.
    #[cold]
    fn undeclared(&mut self, cx: &mut Context<'_>, place: Place) -> Variable
        requires place { Has self.old.draft place }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types × WroteVariable self.new.builder result }
    {
        cx.flaw(self.span, Flaw::UndeclaredVariable);
        self.temporary(cx, self.draft.places().ty(place))
    }

    #[inline(always)]
    pub(super) fn in_local(&self, place: Place) -> Option<Variable>
        requires { Has self.now.draft place }
        ensures wrote { IfSome result (WroteVariable self.now.builder) }
    {
        self.locals[place.index()]
    }

    #[inline(always)]
    pub(super) fn ty(&mut self, cx: &mut Context<'_>, ty: Ty) -> Ty
        requires known { CanEmit self.old cx.old.types × HasTy cx.old.types ty }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
        ensures wrote { WroteType self.new.builder result }
    {
        self.builder.mention(cx.erased(self.span, ty))
    }

    pub(super) fn exact(&mut self, cx: &mut Context<'_>, ty: Ty) -> Ty
        requires known { CanEmit self.old cx.old.types × HasTy cx.old.types ty }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
        ensures wrote { WroteType self.new.builder result }
    {
        self.builder.mention(cx.exact(self.span, ty))
    }
}
