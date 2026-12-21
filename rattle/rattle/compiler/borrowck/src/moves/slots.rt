// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which slots of a state each place has.

ghost { use Rattle.borrowck.specs.Internal.Slots.Layout as spec };
ghost {
  from Rattle.borrowck.specs.Internal.Slots.Layout use
    Closes, Ends, Grows, IsCut, place_count, slot_count
};

use base::checked;
use body::Place;
use std::marker::Model;

/// Why a part of a variable has a state of its own.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Tracking {
    None,
    Moved,
    /// Its value has to be moved or dropped.
    Consumed,
}

/// A tracked place's own slot in a state, and then those of the places in it.
#[derive(Clone, Copy)]
pub struct Slots {
    pub start: u32,
    pub end: u32,
    pub tracking: Tracking,
}

#[derive(Drop)]
pub struct Layout {
    by_place: Vec<Slots>,
    /// The place of each slot that is in use.
    owners: Vec<u32>,
    ghost invariant: {
        spec.AreLaid by_place owners
    },
}

impl Model for Layout {
    ghost Value = { spec.Layout };

    ghost Layout = {
        λ by_place owners. record { by_place = by_place; owners = owners }
    };
}

impl Layout {
    pub fn new() -> Self {
        Layout {
            by_place: Vec::new(),
            owners: Vec::new(),
        }
    }

    /// Makes each place untracked.
    pub fn reset(&mut self, places: u32)
        ensures { (place_count self.new ≡ places) × (slot_count self.new ≡ 0) }
    {
        self.by_place.clear();
        self.owners.clear();
        self.by_place.resize(places as usize, none(Tracking::None));
    }

    #[inline(always)]
    pub fn of(&self, place: Place) -> Slots
        requires { place.field-0 < place_count self.now }
        ensures { result.end ≤ slot_count self.now }
    {
        self.by_place[place.index() as usize]
    }

    /// The place has no slots until it comes into scope.
    pub fn track(&mut self, place: Place, tracking: Tracking)
        requires { place.field-0 < place_count self.old }
        ensures {
            (place_count self.new ≡ place_count self.old)
            × (slot_count self.new ≡ slot_count self.old)
        }
    {
        self.by_place[place.index() as usize] = none(tracking);
    }

    /// Gives the place its own slot.
    #[inline(always)]
    pub fn open(&mut self, place: Place) -> u32
        requires { place.field-0 < place_count self.old }
        ensures grows { Grows self.old self.new }
        ensures slot {
            (result ≡ slot_count self.old) × (slot_count self.new ≡ slot_count self.old + 1)
        }
    {
        let start = checked::to_u32(self.owners.len());
        self.owners.push(place.index());
        self.close(start);
        start
    }

    /// Gives the slot's place every slot from this one on.
    #[inline(always)]
    pub fn close(&mut self, start: u32)
        requires { start < slot_count self.old }
        ensures { Closes self.old self.new start }
    {
        let place = self.owners[start as usize] as usize;
        let slots = Slots {
            start,
            end: checked::to_u32(self.owners.len()),
            tracking: self.by_place[place].tracking,
        };
        self.by_place[place] = slots;
    }

    #[inline(always)]
    pub fn owner(&self, slot: u32) -> Place
        requires { slot < slot_count self.now }
        ensures { result.field-0 < place_count self.now }
    {
        Place::from_index(self.owners[slot as usize])
    }

    pub fn len(&self) -> usize
        ensures count { result ≡ slot_count self.now }
        ensures cut { IsCut self.now.by_place result }
    {
        self.owners.len()
    }

    /// Takes the slots from `first` on from their places.
    pub fn truncate(&mut self, first: usize)
        requires { (first ≤ slot_count self.old) × IsCut self.old.by_place first }
        ensures { Ends self.old self.new first }
    {
        for slot in first..self.owners.len() {
            let place = self.owners[slot] as usize;
            let tracking = self.by_place[place].tracking;
            self.by_place[place] = none(tracking);
        }
        self.owners.truncate(first);
    }
}

#[inline(always)]
fn none(tracking: Tracking) -> Slots
    ensures { (result.start ≡ 0) × (result.end ≡ 0) }
{
    Slots {
        start: 0,
        end: 0,
        tracking,
    }
}
