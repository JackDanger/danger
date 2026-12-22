// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the libraries' items are.

ghost { from Rattle.types.specs.Layout.Places use HasWhole };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as slice_get };

use std::marker::Model;

/// A library, and a position in it.
pub(super) type Place = (u32, u32);

/// A library, and how many items it has.
pub(super) type Whole = (u32, u32);

/// All the items of two libraries, and then some others.
#[derive(Drop)]
pub(super) struct Shared {
    first: Whole,
    second: Whole,
    rest: Vec<Place>,
    ghost is_small: { length rest ≤ 2 ^ 32 },
}

impl Model for Shared {
    ghost { from Rattle.types.specs.Layout.Places use places };

    ghost Value = { List (ℕ × ℕ) };

    ghost Shared = {
        λ first second rest. places first second rest
    };
}

impl Shared {
    pub(super) fn new() -> Self
        ensures { result ≡ [] }
    {
        Shared {
            first: (0, 0),
            second: (0, 0),
            rest: Vec::new(),
        }
    }

    /// It is `None` if an index has no number for some.
    pub(super) fn after(first: Whole, second: Whole, rest: Vec<Place>) -> Option<Self> {
        if rest.len() > u32::MAX as usize {
            return None;
        }
        Some(Shared {
            first,
            second,
            rest,
        })
    }

    pub(super) fn copy_with_room(&self, more: usize) -> Self
        ensures { result ≡ self.now }
    {
        let mut rest = Vec::with_capacity(self.rest.len().saturating_add(more));
        rest.extend_from_slice(&self.rest);
        Shared {
            first: self.first,
            second: self.second,
            rest,
        }
    }

    #[inline]
    pub(super) fn len(&self) -> usize
        ensures value { result ≡ length self.now }
        ensures small { result < 2 ^ 63 }
    {
        self.first.1 as usize + self.second.1 as usize + self.rest.len()
    }

    #[inline]
    pub(super) fn get(&self, position: usize) -> Option<Place>
        ensures value { result ≡ slice_get self.now position }
        ensures beyond { result ≡ None → length self.now ≤ position }
    {
        let Some(later) = position.checked_sub(self.first.1 as usize) else {
            return Some((self.first.0, position as u32));
        };
        let Some(last) = later.checked_sub(self.second.1 as usize) else {
            return Some((self.second.0, later as u32));
        };
        self.rest.as_slice().get(last).copied()
    }

    /// Where a library's items start, if this many of them come in turn. It may miss that they do.
    pub(super) fn start_of(&self, library: usize, count: usize) -> Option<usize>
        ensures { IfSome result λ start. HasWhole self.now start library count }
    {
        if self.first.0 as usize == library && self.first.1 as usize == count {
            return Some(0);
        }
        if self.second.0 as usize == library && self.second.1 as usize == count {
            return Some(self.first.1 as usize);
        }
        None
    }

    pub(super) fn reserve(&mut self, more: usize)
        ensures { self.new ≡ self.old }
    {
        self.rest.reserve(more);
    }

    pub(super) fn push(&mut self, place: Place)
        requires { length self.old < 2 ^ 32 }
        ensures { self.new ≡ self.old ++ [ place ] }
    {
        self.rest.push(place);
    }
}
