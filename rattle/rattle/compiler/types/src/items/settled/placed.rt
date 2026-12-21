// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each of some libraries' ids a place.

ghost { use Rattle.types.specs.Internal.Placed as spec };
ghost { from Rattle.types.specs.Layout.Layers use IsInFiles };
ghost { from RattleLemmas.Options use IfSome, OnSome };
ghost { from RattleLemmas.Quantifiers use Contains };

use super::Pair;
use crate::Library;
use crate::items::layered::Below;
use crate::items::shared::{Place, Whole};
use base::{FixedIndex, ItemId};
use encoding::Keys;
use std::sync::Arc;

/// Where the items of some libraries are.
#[derive(Drop)]
pub(super) struct Placed<'a> {
    pub(super) index: Below,
    pub(super) first: Whole,
    pub(super) second: Whole,
    pub(super) rest: Vec<Place>,
    pub(super) copies: Vec<Copied<'a>>,
}

/// An item whose id an earlier one has.
#[derive(Clone, Copy)]
pub(super) struct Copied<'a> {
    pub(super) id: ItemId,
    pub(super) library: &'a Library,
    pub(super) position: usize,
}

impl<'a> Placed<'a> {
    pub(super) fn of(
        libraries: &[&'a Arc<Library>],
        pair: Option<Pair>,
        parts: &[usize],
    ) -> Option<Self>
        ensures { IfSome result (spec.Places libraries.now parts.now) }
    {
        let mut placed = Placed::first(libraries, pair, parts)?;
        for number in 0..libraries.len() {
            placed.add_other(libraries, pair, parts, number)?;
        }
        Some(placed)
    }

    fn first(libraries: &[&'a Arc<Library>], pair: Option<Pair>, _parts: &[usize]) -> Option<Self>
        ensures { IfSome result λ it. spec.PlacesUpTo libraries.now pair _parts.now it 0 }
    {
        let count = item_count(libraries);
        match pair {
            Some(pair) => Placed::after(libraries, pair, count),
            None => Some(Placed::new(Keys::none(), Keys::none(), (0, 0), (0, 0), count)),
        }
    }

    /// Unless it is one of the pair.
    fn add_other(
        &mut self,
        libraries: &[&'a Arc<Library>],
        pair: Option<Pair>,
        parts: &[usize],
        number: usize,
    ) -> Option<()>
        requires inside { number < length libraries.now }
        requires placed { spec.PlacesUpTo libraries.now pair parts.now self.old number }
        ensures {
            OnSome result (spec.PlacesUpTo libraries.now pair parts.now self.new (number + 1))
        }
    {
        if is_in(pair, number) {
            return Some(());
        }
        let is_part = is_among(parts, number);
        self.add(u32::try_from(number).ok()?, libraries[number], is_part)
    }

    fn new(first_ids: Keys, second_ids: Keys, first: Whole, second: Whole, room: usize) -> Self
        ensures files { spec.HasFiles result first_ids second_ids }
        ensures wholes { (result.first ≡ first) × (result.second ≡ second) }
        ensures rest { (length result.index.rest.ids ≡ 0) × (result.rest ≡ []) }
    {
        Placed {
            index: Below {
                first: first_ids,
                second: second_ids,
                rest: FixedIndex::with_room(room),
            },
            first,
            second,
            rest: Vec::new(),
            copies: Vec::new(),
        }
    }

    fn after(libraries: &[&'a Arc<Library>], pair: Pair, count: usize) -> Option<Self>
        ensures { IfSome result (spec.PlacesPair libraries.now pair.first pair.second) }
    {
        let (one, other) = (
            libraries.get(pair.first as usize)?,
            libraries.get(pair.second as usize)?,
        );
        if pair.stays_in_files {
            let (ids, others) = (one.items.stored_ids()?, other.items.stored_ids()?);
            return Placed::in_files(pair, ids, others, count);
        }
        Placed::in_index(pair, one.ids(), other.ids(), count)
    }

    fn in_files(pair: Pair, ids: Keys, others: Keys, count: usize) -> Option<Self>
        ensures { IfSome result (spec.HasPair pair.first pair.second ids.keys others.keys) }
    {
        let first = (pair.first, u32::try_from(ids.len()).ok()?);
        let second = (pair.second, u32::try_from(others.len()).ok()?);
        let room = count.saturating_sub(ids.len()).saturating_sub(others.len());
        Some(Placed::new(ids, others, first, second, room))
    }

    fn in_index(pair: Pair, ids: &[ItemId], others: &[ItemId], count: usize) -> Option<Self>
        ensures { IfSome result (spec.HasPair pair.first pair.second ids.now others.now) }
    {
        let first = (pair.first, u32::try_from(ids.len()).ok()?);
        let second = (pair.second, u32::try_from(others.len()).ok()?);
        let mut placed = Placed::new(Keys::none(), Keys::none(), first, second, count);
        add_new(&mut placed.index.rest, ids)?;
        add_new(&mut placed.index.rest, others)?;
        Some(placed)
    }

    fn add(&mut self, number: u32, library: &'a Library, is_part: bool) -> Option<()>
        ensures keeps { OnSome result (spec.Adds self.old self.new number library.now) }
        ensures covers {
            spec.IsEven self.old
            → OnSome result (spec.Covers self.new library.now number (is_part ≡ true))
        }
    {
        let ids = library.ids();
        for position in 0..ids.len() {
            self.add_one(number, library, position, ids[position], is_part)?;
        }
        Some(())
    }

    #[inline]
    fn add_one(
        &mut self,
        number: u32,
        library: &'a Library,
        position: usize,
        id: ItemId,
        is_part: bool,
    ) -> Option<()>
        requires { spec.IsIdAt library.now position id }
        ensures keeps { OnSome result (spec.Adds self.old self.new number library.now) }
        ensures covers {
            spec.IsEven self.old
            → OnSome result (spec.IsCovered self.new library.now number position id (is_part ≡ true))
        }
    {
        if self.index.has_in_files(id) {
            if !is_part {
                self.add_copy(number, library, position, id);
            }
            return Some(());
        }
        if !self.add_id(number, library, position, id)? {
            self.add_copy(number, library, position, id);
        }
        Some(())
    }

    /// Says whether it is new.
    #[inline]
    fn add_id(
        &mut self,
        number: u32,
        _library: &Library,
        position: usize,
        id: ItemId,
    ) -> Option<bool>
        requires is_id { spec.IsIdAt _library.now position id }
        requires outside { ¬ IsInFiles self.old.index id }
        ensures adds { result ≡ Some true → spec.Adds self.old self.new number _library.now }
        ensures places {
            result ≡ Some true
            → spec.IsEven self.old
            → spec.place_in self.new id ≡ Some (number, position)
        }
        ensures old { result ≡ Some false → self.new ≡ self.old }
    {
        let place = (number, u32::try_from(position).ok()?);
        if !self.index.rest.add(id)? {
            return Some(false);
        }
        self.rest.push(place);
        Some(true)
    }

    fn add_copy(&mut self, _number: u32, library: &'a Library, position: usize, id: ItemId)
        ensures adds { spec.Adds self.old self.new _number library.now }
        ensures lists { spec.IsCopy self.new library.now position id }
    {
        self.copies.push(Copied {
            id,
            library,
            position,
        });
    }
}

fn item_count(libraries: &[&Arc<Library>]) -> usize {
    let mut count = 0usize;
    for library in libraries {
        count = count.saturating_add(library.len());
    }
    count
}

fn is_among(parts: &[usize], number: usize) -> bool
    ensures { result ≡ true → Contains parts.now number }
{
    for index in 0..parts.len() {
        if parts[index] == number {
            return true;
        }
    }
    false
}

fn is_in(pair: Option<Pair>, number: usize) -> bool
    ensures { result ≡ true → spec.IsIn pair number }
{
    match pair {
        Some(it) => it.first as usize == number || it.second as usize == number,
        None => false,
    }
}

/// It fails if one isn't new.
fn add_new(index: &mut FixedIndex, ids: &[ItemId]) -> Option<()>
    ensures { OnSome result (spec.AreAdded index.old index.new ids.now (length ids.now)) }
{
    for position in 0..ids.len() {
        if !index.add(ids[position])? {
            return None;
        }
    }
    Some(())
}
