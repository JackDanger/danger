// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Places, as the checker's steps name them.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::{Function, Home, Operand, Place, Statement, Step, Variable};
use crate::ownership::ancestors::{Climb, Link};
use crate::ownership::values::{contains, field_of};
use crate::terms::expr::{Expr, count, plus};
use crate::terms::forms::{Borrowed, Form};
use crate::terms::instances::Type;
use types::{Access, Head};

/// Lowering's scratch locals, by position.
pub(crate) const CURSOR: u32 = 0;

pub(crate) const TABLE: u32 = 1;

pub(crate) const COUNT: u32 = 2;

pub(crate) const TAG: u32 = 3;

pub(crate) const UNIT: u32 = 4;

pub(crate) const FIRST_ELEMENT: u32 = 6;

/// Each temporary that is written to a whole variable in memory, with that variable.
pub(crate) fn stored_temporaries<'a>(function: Function<'a>) -> Vec<(Variable<'a>, Variable<'a>)> {
    let (places, body, mut found) = (function.places(), function.body(), Vec::new());
    for point in body.points() {
        if let Statement::Write(place, Operand::Move(it) | Operand::Copy(it)) = function.statement(
            point,
        )
            && places.split(place).is_none()
            && !matches!(function.declaration(places.root(place)).home, Home::InLocal)
            && function.name(function.declaration(it).site).is_empty()
        {
            found.push((it, places.root(place)));
        }
    }
    found
}

impl<'a> Builder<'a> {
    pub(crate) fn is_mut(&self, place: Place<'a>) -> bool {
        self.head_of(place) == Head::Reference(Access::Unique)
            || self.is_unpinned(place)
            || self.is_projecting(place)
    }

    /// The same test, by the place's type. It gives what the `&mut` points to.
    pub(crate) fn as_mut<'t>(
        &self,
        place: Place<'a>,
        ty: &'t Type<'a>,
    ) -> Option<&'t Borrowed<'a>> {
        match ty.form() {
            Form::Reference(Access::Unique, it) if !self.is_receiver(place) => Some(it),
            _ => None,
        }
    }

    /// Either that, or a `&pin mut` whose struct's fields the function reaches.
    pub(crate) fn as_unique<'t>(
        &self,
        place: Place<'a>,
        ty: &'t Type<'a>,
    ) -> Option<&'t Borrowed<'a>> {
        if self.is_projecting(place) {
            ty.borrowed()
        } else {
            self.as_mut(place, ty)
        }
    }

    /// If the place has a slice, whether that is a `&mut`, and its element.
    pub(crate) fn as_slice<'t>(
        &self,
        place: Place<'a>,
        ty: &'t Type<'a>,
    ) -> Option<(bool, &'t Type<'a>)> {
        match ty.form() {
            Form::Slice { is_mut, elements } if !self.is_receiver(place) => Some((
                *is_mut,
                &elements.target,
            )),
            _ => None,
        }
    }

    pub(crate) fn is_in_memory(&self, place: Place<'a>) -> bool {
        let (places, mut next) = (self.function.places(), place);
        while let Some((parent, step)) = places.split(next) {
            if matches!(step, Step::Deref | Step::Element(_)) {
                return true;
            }
            next = parent;
        }
        !self.is_in_local(places.root(next))
    }

    pub(crate) fn is_whole_local(&self, place: Place<'a>) -> bool {
        self.function.places().split(place).is_none() && !self.is_in_memory(place)
    }

    pub(crate) fn field_place(
        &self,
        place: Place<'a>,
        variant: u32,
        index: u32,
    ) -> Option<Place<'a>> {
        let places = self.function.places();
        places
            .find(place, Step::Payload { variant, index })
            .or(places.find(place, Step::Field(index)))
    }

    /// A variable in memory gets its value through a temporary, which goals call by the variable's name.
    /// So borrowing a variable renames nothing.
    pub(crate) fn name_for_goals(&self, variable: Variable<'a>) -> &'a str {
        match self.walk.stored_in.iter().find(|it| it.0 == variable) {
            Some(it) => self.variable_name(it.1),
            None => self.variable_name(variable),
        }
    }

    /// What an invariant, a measure or a `prove!` calls it. It is empty for a temporary.
    pub(crate) fn name_for_claims(&self, variable: Variable<'a>) -> &str {
        match self.walk.unnamed.iter().find(|it| it.0 == variable) {
            Some(it) => it.1.as_str(),
            None => self.variable_name(variable),
        }
    }

    /// As a goal has it, such as `self-items`.
    pub(crate) fn place_name(&self, place: Place<'a>) -> String {
        let places = self.function.places();
        let climb = Climb::to_variable(places, place);
        let mut variable = self.name_for_goals(places.root(climb.top()));
        if variable.is_empty() {
            variable = self.name_for_claims(places.root(climb.top()));
        }
        let mut name = String::from(if variable.is_empty() {
            "value"
        } else {
            variable
        });
        for link in climb.links().iter().rev() {
            if let Some((variant, index)) = field_of(link.step) {
                name.push('-');
                name.push_str(&self.field_name(link.parent, variant, index));
            }
        }
        name
    }

    // Moves

    pub(crate) fn note_moved(&mut self, place: Place<'a>) {
        if !self.state.maybe_moved.contains(&place) {
            self.state.maybe_moved.push(place);
        }
    }

    pub(crate) fn note_filled(&mut self, place: Place<'a>) {
        self.note_mended(place, true);
        let places = self.function.places();
        self.state
            .maybe_moved
            .retain(|it| !contains(places, place, *it));
        self.state
            .partly_spent
            .retain(|it| !contains(places, place, *it));
    }

    pub(crate) fn may_be_moved(&self, place: Place<'a>) -> bool {
        for other in &self.state.maybe_moved {
            if self.contains(*other, place) {
                return true;
            }
        }
        false
    }

    // Paths

    /// In an `async fn`, the pointers to the frame and the context come first.
    pub(crate) fn local_of(&self, variable: Variable<'a>) -> u32 {
        self.local_at(variable.index())
    }

    pub(crate) fn local(&self, variable: Variable<'a>) -> Expr<'a> {
        self.exprs.number(self.local_of(variable))
    }

    fn local_at(&self, index: u32) -> u32 {
        if let Some(local) = self.openings.numbering().and_then(|it| it.local(index)) {
            return local;
        }
        plus(index, if self.is_async() { 2 } else { 0 })
    }

    pub(crate) fn first_flag(&self) -> u32 {
        self.local_at(self.function.variable_count())
    }

    /// Lowering's scratch locals follow the variables and their flags.
    pub(crate) fn scratch(&self, index: u32) -> u32 {
        plus(
            plus(self.first_flag(), count(self.function.flag_count())),
            index,
        )
    }

    /// Past every local. An opening numbers its own variables on from the scratch ones.
    pub(crate) fn first_ghost(&self) -> u32 {
        let opened = if self.openings.hidden.is_empty() {
            0
        } else {
            self.function.variable_count()
        };
        plus(plus(self.scratch(FIRST_ELEMENT), 2), opened)
    }

    /// Gives the place as a `Where`, and shows that each variant on the way is there. If it is a field of
    /// a local, then MIR extracts it into `destination`.
    pub(crate) fn reach(
        &mut self,
        place: Place<'a>,
        destination: u32,
    ) -> Result<Expr<'a>, Unsupported> {
        self.recall_above(place)?;
        self.locate(place, destination, false)
    }

    /// For a ghost step on a `&mut`'s value.
    pub(crate) fn locate_reference(
        &mut self,
        reference: Place<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        self.enter_reference(reference);
        self.locate(
            reference,
            self.scratch(CURSOR),
            self.is_in_memory(reference),
        )
    }

    pub(crate) fn enter_reference(&mut self, reference: Place<'a>) {
        let (root, general) = (self.root_type(reference), self.note_entered(reference));
        let Ok(borrowed) = self.borrowed(&general) else {
            return;
        };
        let position = self.position_of(borrowed.lifetime);
        if !self.row(&root).entered.contains(&position) {
            self.row(&root).entered.push(position);
        }
    }

    /// Whether the function goes behind a `&mut` in it whose key is neither alive nor retired.
    pub(crate) fn has_expired(&mut self, ty: &Type<'a>) -> bool {
        let (regions, entered) = (self.lifetimes_in(ty), self.row(ty).entered.clone());
        for (index, region) in regions.iter().copied().enumerate() {
            let position = self.exprs.number(plus(count(index), 1));
            if !entered.contains(&position) || self.has_retired_key(region) {
                continue;
            }
            for key in &self.keys_in(region) {
                if self.is_local_key(*key) && !self.state.alive.contains(key) {
                    return true;
                }
            }
        }
        false
    }

    pub(crate) fn locate(
        &mut self,
        place: Place<'a>,
        destination: u32,
        is_loaded: bool,
    ) -> Result<Expr<'a>, Unsupported> {
        if self.is_pinned_place(place) {
            return self.unsupported("a use of a pinned place, other than by `&pin mut` or `&`");
        }
        let (x, mut path) = (self.exprs, Vec::new());
        self.project(place, destination, &mut path)?;
        if is_loaded {
            path.push(x.call("loaded", &[x.number(destination)]));
        }
        self.located_by(place, &path)
    }

    /// The path leads to the place, and may go on from there.
    pub(crate) fn located_by(
        &mut self,
        place: Place<'a>,
        path: &[Expr<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, variable) = (self.exprs, self.function.places().root(place));
        let (ty, number) = (self.binding(variable).ty, self.local(variable));
        if self.has_expired(&ty) {
            return self.unsupported("a use of a value after one of its lifetimes has ended");
        }
        self.note_entered(place);
        if let Some(element) = self.element_above(place) {
            return Ok(x.call("in_local", &[x.number(element.local), x.list(path)]));
        }
        Ok(if self.is_in_local(variable) {
            x.call("in_local", &[number, x.list(path)])
        } else if self.is_pinned(self.function.places().of(variable)) {
            x.call(
                "on_stack",
                &[number, x.number(self.pinned_number(&ty)), x.list(path)],
            )
        } else {
            x.call(
                "on_stack",
                &[number, x.number(self.type_number(&ty)), x.list(path)],
            )
        })
    }

    pub(crate) fn project(
        &mut self,
        place: Place<'a>,
        destination: u32,
        path: &mut Vec<Expr<'a>>,
    ) -> Result<(), Unsupported> {
        let (x, (climb, element)) = (self.exprs, self.climb_to_element(place));
        if let Some(element) = element {
            let referent = self.type_number(&element.borrowed.target);
            path.push(x.call("behind_mut", &[x.number(referent)]));
        }
        for link in climb.links().iter().rev() {
            let local = if link.place == place {
                destination
            } else {
                self.scratch(CURSOR)
            };
            self.project_link(*link, local, path)?;
        }
        Ok(())
    }

    pub(crate) fn field_projection(
        &mut self,
        parent: Place<'a>,
        variant: u32,
        index: u32,
        destination: u32,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, field) = (self.exprs, self.field_step(parent, variant, index)?);
        Ok(if self.is_in_memory(parent) {
            x.call("in_field", &[field])
        } else {
            x.call("extracted", &[field, x.number(destination)])
        })
    }

    fn project_link(
        &mut self,
        link: Link<'a>,
        destination: u32,
        path: &mut Vec<Expr<'a>>,
    ) -> Result<(), Unsupported> {
        let (x, cursor) = (self.exprs, self.scratch(CURSOR));
        let Link {
            parent,
            step,
            place,
        } = link;
        if self.is_receiver(parent) {
            return Ok(());
        }
        self.enter_pinned(parent)?;
        if let Some((variant, index)) = field_of(step) {
            path.push(self.field_projection(parent, variant, index, destination)?);
            return Ok(());
        }
        if let Step::Element(index) = step {
            let Some(it) = self.reached_at(place).cloned() else {
                return self.unsupported("this use of an element");
            };
            path.push(self.index_step(&it, index));
            return Ok(());
        }
        if self.is_pinning(parent) {
            return self.unsupported(
                "a place behind this `&pin mut` (reborrow it into a new variable)",
            );
        }
        if step != Step::Deref || !self.is_mut(parent) {
            return self.unsupported("a place behind this kind of pointer");
        }
        self.check_pointer_lasts(parent)?;
        if self.is_in_memory(parent) {
            path.push(x.call("loaded", &[x.number(cursor)]));
        }
        let referent = self.type_of(place);
        path.push(x.call("behind_mut", &[x.number(self.type_number(&referent))]));
        Ok(())
    }

    pub(crate) fn field_step(
        &mut self,
        parent: Place<'a>,
        variant: u32,
        index: u32,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, ty) = (self.exprs, self.type_of(parent));
        if self.is_closed_to_us(parent) {
            return self.unsupported(
                "a field of another crate's struct that has private ones, and a model or recursion",
            );
        }

        self.note_opened(&ty);
        if self.variant_count(parent) == 1 {
            return Ok(x.call("of_struct", &[x.number(index)]));
        }
        let exists = match self.state.variant_at(parent) {
            Some(known) if known.variant == variant => known.proof,
            _ => return self.unsupported("a field of an enum whose variant isn't known"),
        };
        self.show(exists);
        Ok(x.call("of_variant", &[x.number(variant), x.number(index)]))
    }
}
