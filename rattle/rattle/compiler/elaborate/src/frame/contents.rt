// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types whose values a future may hold while it isn't running, which decide its markers.
//!
//! Those are its parameters', and those of the variables that an `await` keeps. One that was never
//! borrowed doesn't count once it is dead or surely moved, though it may still have room in the frame.

ghost { from Rattle.elaborate.specs.Internal.Drafting use Has };

use crate::draft::Draft;
use crate::drops::moves::Fullness;
use crate::frame::Liveness;
use crate::place::{Origin, Place, Step, Use};
use body::Variable;
use std::collections::{HashMap, HashSet};
use types::Ty;

#[derive(Drop)]
pub(crate) struct Contents {
    /// The variables that are borrowed anywhere, in whole or in part.
    borrowed: HashSet<usize>,
    /// The residents that no `await` has held yet, by their variables.
    residents: HashMap<u32, Place>,
    /// Those with a part that is written alone.
    written_in_parts: HashSet<usize>,
    /// For each variable, the last `await` that would release it, and whether it was surely moved there.
    released_at: HashMap<usize, (usize, bool)>,
    seen: HashSet<Ty>,
    types: Vec<Ty>,
}

impl Contents {
    pub fn new() -> Self {
        Contents {
            borrowed: HashSet::new(),
            residents: HashMap::new(),
            written_in_parts: HashSet::new(),
            released_at: HashMap::new(),
            seen: HashSet::new(),
            types: Vec::new(),
        }
    }

    pub fn of(draft: &Draft) -> Self {
        let (mut it, places) = (Contents::new(), draft.places());
        for parameter in draft.parameters() {
            it.add(draft, parameter.place);
        }

        // A place comes after the one that it is in.
        for index in (0..places.len()).rev() {
            it.note_uses(draft, places.at(index));
        }
        it
    }

    pub fn add(&mut self, draft: &Draft, variable: Place)
        requires { Has draft.now variable }
    {
        let ty = draft.places().ty(variable);
        if self.seen.insert(ty) {
            self.types.push(ty);
        }
    }

    pub fn note_resident(&mut self, variable: Variable, place: Place) {
        self.residents.insert(variable.index(), place);
    }

    /// An unpacked enum is empty, though its fields may not be.
    pub fn note_released(
        &mut self,
        draft: &Draft,
        variable: Place,
        position: usize,
        fullness: Fullness,
    )
        requires { Has draft.now variable }
    {
        let is_moved = fullness == Fullness::Empty && !draft.places().is(variable, Use::Unpacked);
        self.released_at
            .insert(variable.index(), (position, is_moved));
    }

    /// Of the variables that the `await` at this position keeps.
    pub fn add_residents(
        &mut self,
        draft: &Draft,
        liveness: &Liveness,
        kept: &[Variable],
        position: usize,
    ) {
        for variable in kept {
            if let Some(&place) = self.residents.get(&variable.index())
                && place.index() < draft.places().len() as usize
                && self.may_have_value(draft, liveness, place, position)
            {
                self.residents.remove(&variable.index());
                self.add(draft, place);
            }
        }
    }

    pub fn types(&self) -> &[Ty] {
        &self.types
    }

    fn may_have_value(
        &self,
        draft: &Draft,
        liveness: &Liveness,
        variable: Place,
        position: usize,
    ) -> bool
        requires { Has draft.now variable }
    {
        let (places, is_borrowed) = (draft.places(), self.borrowed.contains(&variable.index()));
        let has_begun = liveness.has_begun(variable, position);
        match self.released_at.get(&variable.index()) {
            Some(&(at, true)) if at == position => return is_borrowed && has_begun,
            Some(&(at, false)) if at == position => {}
            // Its `let` hasn't finished.
            _ if self.is_bound_whole(draft, variable) => return false,
            _ => {}
        }

        // Only a `let` with no value, or what is left of a box or an array, can get one later in a loop
        // and bring it to the next turn.
        let is_brought = places.is(variable, Use::OutlastsTurn)
            && liveness.begins_in_loop_around(variable, position);
        if !has_begun && !is_brought && !places.is(variable, Use::Unassigned) {
            return false;
        }
        is_borrowed
            || liveness.is_live(variable, position)
            || places.is(variable, Use::DroppedFrom)
            || places.is(variable, Use::HoldsTracked)
    }

    fn is_bound_whole(&self, draft: &Draft, variable: Place) -> bool
        requires { Has draft.now variable }
    {
        matches!(draft.places().origin(variable), Origin::Variable(it) if it.name.len() > 0)
            && !self.written_in_parts.contains(&variable.index())
    }

    fn note_uses(&mut self, draft: &Draft, place: Place)
        requires { Has draft.now place }
    {
        let places = draft.places();
        if places.is(place, Use::Shared) || places.is(place, Use::Lent) {
            self.borrowed.insert(place.index());
        }
        let parent = match places.origin(place) {
            Origin::Inside(parent, step) if step != Step::Deref => parent,
            _ => return,
        };
        if self.borrowed.contains(&place.index()) {
            self.borrowed.insert(parent.index());
        }
        if places.is(place, Use::Written) || self.written_in_parts.contains(&place.index()) {
            self.written_in_parts.insert(parent.index());
        }
    }
}
