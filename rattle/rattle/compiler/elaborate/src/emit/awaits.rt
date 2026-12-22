// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What only a coroutine has.

ghost { from Rattle.elaborate.specs.Internal.Bound use bound };
ghost { from Rattle.elaborate.specs.Internal.Drafting use Has, HasOperands };
ghost {
  from Rattle.elaborate.specs.Internal.Emitting use
    CanEmit, Continues, EntersAwait, HasParameters, IsInBody, IsOutside
};
ghost { from Rattle.elaborate.specs.Internal.Ends use Holds };
ghost { from Rattle.elaborate.specs.Internal.Output use Grows, WroteVariable };
ghost { from Rattle.elaborate.specs.Internal.Planning use variable_end };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasTy };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::context::Context;
use crate::draft::Declared;
use crate::drops::moves::Fullness;
use crate::emit::Emitter;
use crate::frame::{Contents, Member, Slots, guess_size};
use crate::op::{List, Value};
use crate::place::{Origin, Place, Places, Use};
use base::SmallVec;
use base::checked::to_u32;
use body::{Declaration, Home, Note, Operand, Site, Statement, Variable};
use limits::MAX_COPIED_AT_AWAIT;
use std::collections::HashSet;
use std::mem::replace;
use types::{Head, LangItem, Scalar, Ty};
use walk::{Postorder, Step};

fn is_moved(places: &Places, variable: Place) -> bool
    requires { Holds places.now variable }
{
    places.is(variable, Use::Moved) || places.is(variable, Use::Split)
}

impl Emitter {
    pub(super) fn begin_contents(&mut self, is_coroutine: bool)
        ensures { self.new ≡ record self.old { contents = self.new.contents } }
    {
        if is_coroutine {
            self.contents = Contents::of(&self.draft);
        }
    }

    /// Of the last coroutine that it wrote.
    pub(crate) fn held_types(&self) -> &[Ty] {
        self.contents.types()
    }

    /// Whether it may have no value at an `await`, or else would cost too much to copy there. A local holds
    /// nothing between a move and the next assignment, and so needn't be `Send`.
    pub(super) fn can_not_be_copied(&self, cx: &mut Context<'_>, variable: Place) -> bool
        requires variable { Has self.now.draft variable }
        requires known { CanEmit self.now cx.old.types }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let places = self.draft.places();
        places.is(variable, Use::Suspended)
            && (places.is(variable, Use::Unassigned)
                || places.is(variable, Use::MayBeUnfilled)
                || (self.liveness.crosses_too_many(variable)
                    && !(self.liveness.is_reassigned(variable) && is_moved(places, variable))
                    && matches!(places.origin(variable), Origin::Variable(it) if it.name.len() > 0))
                || (!self.liveness.is_worth_copying(variable) && cx.is_copy(places.ty(variable)))
                || (self.liveness.crosses_an_await(variable)
                    && guess_size(cx, places.ty(variable)) > MAX_COPIED_AT_AWAIT))
    }

    /// The awaited futures count as the largest, so that they all share one slot.
    pub(super) fn add_resident(
        &mut self,
        cx: &mut Context<'_>,
        place: Place,
        variable: Variable,
        ty: Ty,
        index: usize,
    )
        requires place { Has self.old.draft place }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let places = self.draft.places();
        let size = if places.is(place, Use::Awaited) {
            u64::MAX
        } else {
            guess_size(cx, places.ty(place)) as u64
        };
        self.slots
            .add_resident(Member { variable, ty }, size, index);
        self.contents.note_resident(variable, place);
    }

    #[inline(always)]
    pub(super) fn find_residents(&mut self)
        ensures { Continues self.old self.new }
    {
        if !self.liveness.has_awaits() {
            return;
        }
        for &place in &self.liveness.found_at(&self.draft, self.position) {
            self.find_resident(place);
        }
    }

    /// An awaited future's address is always at hand.
    fn find_resident(&mut self, place: Place)
        ensures { Continues self.old self.new }
    {
        if place.index() >= self.places.len() || self.draft.places().is(place, Use::Awaited) {
            return;
        }
        let Some(whole) = self.places[place.index()] else {
            return;
        };
        let variable = self.builder.root_of(whole);
        if self.builder.declaration(variable).home == Home::InFrame {
            self.push(Statement::Note(Note::Find(variable)));
        }
    }

    /// Gives the variable that its result goes to.
    pub(crate) fn begin_await(
        &mut self,
        cx: &mut Context<'_>,
        site: Site,
        output: Place,
        future: Place,
        polled: Place,
        witness: Ty,
        live: List,
    ) -> Variable
        requires output { Has self.old.draft output }
        requires future { Has self.old.draft future }
        requires polled { Has self.old.draft polled }
        requires live { HasOperands self.old.draft live }
        requires known {
            CanEmit self.old cx.old.types × HasTy cx.old.types witness × IsInBody self.old
        }
        ensures enters { EntersAwait self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
        ensures wrote { WroteVariable self.new.builder result }
    {
        let mut kept = self.live_variables(cx, live);
        self.add_those_in_memory(&mut kept);
        self.contents
            .add_residents(&self.draft, &self.liveness, &kept, self.position);

        self.contents.add(&self.draft, future);

        let awaited = self.variable(cx, future);
        let destination = self.destination(cx, output);
        let (result, evidence) = (self.variable(cx, polled), self.ty(cx, witness));
        self.builder
            .begin_await(site, destination, awaited, result, evidence, &kept);
        destination
    }

    fn live_variables(&mut self, cx: &mut Context<'_>, live: List) -> Vec<Variable>
        requires live { HasOperands self.old.draft live }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures wrote { bound result variable_end ≤ self.new.builder.variables }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let (mut kept, mut seen) = (Vec::new(), HashSet::new());
        for &value in SmallVec::from_slice(self.draft.values(live)).as_slice() {
            let fullness = self.plan.next_fullness();
            if let Value::Copy(place) = value
                && self.is_needed(place, fullness != Fullness::Full)
                && seen.insert(place.index())
            {
                let variable = self.variable(cx, place);
                self.keep_copy(variable, &mut kept);
                self.note_kept(place, fullness);
            }
        }
        kept
    }

    fn note_kept(&mut self, variable: Place, fullness: Fullness)
        requires { Has self.old.draft variable }
        ensures { self.new ≡ record self.old { contents = self.new.contents } }
    {
        if self.in_local(variable).is_some() {
            self.contents.add(&self.draft, variable);
        } else {
            self.contents
                .note_released(&self.draft, variable, self.position, fullness);
        }
    }

    /// Whether it has to outlast the `await` that is being written.
    fn is_needed(&self, variable: Place, may_be_moved: bool) -> bool
        requires { Has self.now.draft variable }
    {
        if self.in_local(variable).is_none() {
            return self.is_declared(variable) && !self.slots.is_taken_apart(variable);
        }
        let is_live = self.liveness.is_live(variable, self.position);
        !may_be_moved && (is_live || self.draft.places().is(variable, Use::HoldsTracked))
    }

    fn keep_copy(&mut self, variable: Variable, kept: &mut Vec<Variable>)
        requires variable { WroteVariable self.old.builder variable }
        requires kept { bound kept.old variable_end ≤ self.old.builder.variables }
        ensures continues { Continues self.old self.new }
        ensures kept { bound kept.new variable_end ≤ self.new.builder.variables }
    {
        let declaration = self.builder.declaration(variable);
        let (home, ty) = (declaration.home, declaration.ty);
        if home != Home::InLocal {
            return;
        }
        kept.push(variable);

        if (variable.index() as usize) < self.draft.parameters().len() {
            self.slots.keep_parameter(variable, self.position);
        } else {
            self.slots.add_copy(Member { variable, ty }, self.position);
        }
    }

    fn add_those_in_memory(&self, kept: &mut Vec<Variable>)
        requires { bound kept.old variable_end ≤ self.now.builder.variables }
        ensures { All (WroteVariable self.now.builder) kept.new }
    {
        for &variable in &self.in_scope {
            if self.builder.declaration(variable).home != Home::InLocal {
                kept.push(variable);
            }
        }
    }

    /// Each has a type with room for any of its variables, unless it is in a parameter's field.
    pub(crate) fn shared_slots(&mut self, cx: &mut Context<'_>) -> Vec<(Ty, Vec<Variable>)>
        requires known { CanEmit self.old cx.old.types }
        ensures typed { Extends cx.old.types cx.new.types × Continues self.old self.new }
    {
        let parameters = self.incoming(cx);
        let sharing = replace(&mut self.slots, Slots::new()).finish(&parameters);
        let mut shared = with_no_room(cx, &sharing.in_parameters);
        for members in &sharing.own {
            let (variables, types) = variables_and_types(members);
            if variables.len() > 1
                && let Some(slot) = self.overlap(cx, &types)
            {
                shared.push((slot, variables));
            }
        }
        shared
    }

    /// The parameters as they are passed, each with the type that a variable holding it has.
    fn incoming(&mut self, cx: &mut Context<'_>) -> Vec<Member>
        requires known { CanEmit self.old cx.old.types }
        ensures typed { Extends cx.old.types cx.new.types × Continues self.old self.new }
    {
        let mut members = Vec::new();
        while let Some(&parameter) = self.draft.parameters().get(members.len()) {
            let variable = Variable::from_index(to_u32(members.len()));
            let ty = self.ty(cx, self.draft.places().ty(parameter.place));
            members.push(Member { variable, ty });
        }
        members
    }

    fn overlap(&self, cx: &mut Context<'_>, types: &[Ty]) -> Option<Ty>
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let mut halves = Postorder::new(types);
        loop {
            match halves.step() {
                Step::Enter(some) if some.len() < 2 => halves.finish(*some.first()?),
                Step::Enter(some) => {
                    let (left, right) = some.split_at(some.len() / 2);
                    halves.open(some, &[left, right]);
                }
                Step::Leave(_) => {
                    let head = Head::Named(cx.required(self.span, LangItem::Overlap)?);
                    let both = cx.memory.writer.make(head, halves.results());
                    halves.finish(both);
                }
                Step::Done => return Some(halves.result()),
            }
        }
    }

    /// Drops the parameters in order, as the fields of a struct.
    pub(crate) fn cancel_unstarted(&mut self, cx: &mut Context<'_>, parameters: &[Declared])
        requires parameters { HasParameters self.old parameters.now × IsInBody self.old }
        requires known { CanEmit self.old cx.old.types × IsOutside self.old }
        ensures typed {
            Extends cx.old.types cx.new.types
            × IsOutside self.new
            × Grows self.old.builder self.new.builder
        }
    {
        self.builder.begin_cancel();
        for index in 0..parameters.len() {
            let ty = self.draft.places().ty(parameters[index].place);
            let parameter = Variable::from_index(to_u32(index));
            if cx.is_trivial(ty) {
                continue;
            }
            match cx.witness(LangItem::Drop, ty) {
                Some(witness) => self.drop_parameter(cx, parameter, ty, witness),
                None => cx.report(
                    self.builder.declaration(parameter).site.span(),
                    Error::LinearInFuture,
                ),
            }
        }
    }

    fn drop_parameter(
        &mut self,
        cx: &mut Context<'_>,
        parameter: Variable,
        inferred: Ty,
        witness: Ty,
    )
        requires known {
            CanEmit self.old cx.old.types × HasTy cx.old.types inferred × HasTy cx.old.types witness
        }
        requires wrote { WroteVariable self.old.builder parameter }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let start = self.in_scope.len();
        self.builder.begin_scope(Site::at(self.span));
        let ty = self.ty(cx, inferred);
        let variable = self.add_variable(Declaration {
            site: Site::at(self.span),
            ty,
            is_mutable: true,
            is_pinned: false,
            home: Home::OnStack,
        });
        let place = self.builder.place_of(variable);
        self.push(Statement::Write(place, Operand::Move(parameter)));
        let evidence = self.ty(cx, witness);
        self.push(Statement::Drop(place, evidence));
        self.end_scope(start);
    }

    fn variable(&mut self, cx: &mut Context<'_>, place: Place) -> Variable
        requires place { Has self.old.draft place }
        requires known { CanEmit self.old cx.old.types }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types × WroteVariable self.new.builder result }
    {
        let whole = self.place(cx, place);
        self.builder.root_of(whole)
    }
}

fn with_no_room(cx: &mut Context<'_>, slots: &[Vec<Variable>]) -> Vec<(Ty, Vec<Variable>)>
    ensures typed { Extends cx.old.types cx.new.types }
{
    let mut shared = Vec::new();
    for variables in slots {
        let unit = cx.memory.writer.make(Head::Scalar(Scalar::Unit), &[]);
        shared.push((unit, variables.clone()));
    }
    shared
}

/// No type is listed twice.
fn variables_and_types(members: &[Member]) -> (Vec<Variable>, Vec<Ty>) {
    let (mut variables, mut types, mut seen) = (Vec::new(), Vec::new(), HashSet::new());
    for &member in members {
        variables.push(member.variable);
        if seen.insert(member.ty) {
            types.push(member.ty);
        }
    }
    (variables, types)
}
