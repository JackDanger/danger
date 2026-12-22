// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where each of the tree's variables is, for those that one function declares.

ghost { from Rattle.elaborate.specs.Internal.Bound use bound };
ghost { from Rattle.elaborate.specs.Internal.Ends use any_end, place_end };

use crate::place::Place;

/// A closure declares few of the tree's variables, so this spans only those.
#[derive(Drop)]
pub(crate) struct Variables {
    /// The index of the variable that the first entry is for.
    first: usize,
    places: Vec<Option<Place>>,
}

impl Variables {
    pub fn new() -> Self
        ensures { bound result.places any_end ≡ 0 }
    {
        Variables {
            first: 0,
            places: Vec::new(),
        }
    }

    pub fn clear(&mut self)
        ensures { bound self.new.places any_end ≡ 0 }
    {
        self.places.clear();
    }

    #[inline(always)]
    pub fn get(&self, index: usize) -> Option<Place>
        ensures { any_end result ≤ bound self.now.places any_end }
    {
        if index >= self.first && index - self.first < self.places.len() {
            self.places[index - self.first]
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn set(&mut self, index: usize, place: Place)
        ensures {
            bound self.new.places any_end
            ≤ max (bound self.old.places any_end) (place_end place)
        }
    {
        if self.places.is_empty() {
            self.first = index;
        } else if index < self.first {
            self.start_by(index);
        }
        set_growing(&mut self.places, index - self.first, place);
    }

    /// It at least doubles where it can, so that this is rare.
    #[cold]
    fn start_by(&mut self, index: usize)
        requires { index < self.old.first }
        ensures first { self.new.first ≤ index }
        ensures places { bound self.new.places any_end ≤ bound self.old.places any_end }
    {
        let first = index.saturating_sub(self.places.len());
        let mut places = vec![None; self.first - first];
        places.append(&mut self.places);
        (self.first, self.places) = (first, places);
    }
}

#[inline(always)]
fn set_growing(all: &mut Vec<Option<Place>>, index: usize, place: Place)
    ensures { bound all.new any_end ≤ max (bound all.old any_end) (place_end place) }
{
    while all.len() <= index {
        all.push(None);
    }
    all[index] = Some(place);
}
