// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items that were found before, so that finding one again takes one probe.

ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from Rattle.types.specs.Internal.Found use Agrees, AgreesAt, IsRecalled, cell_index };
ghost { from Rattle.types.specs.Internal.World use listing, seen };
ghost { use Rattle.types.specs.Layout.Lookup as lookup };
ghost { from Rattle.types.specs.Layout.Lookup use at_position, item_at, items_of, position_of };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from std.Option use map as option_map };

use super::Items;
use super::layered::LayeredIndex;
use super::shared::Shared;
use crate::{Item, Library};
use base::{ItemId, Snapshot};
use memo::{Memo, Suits};
use std::marker::Model;
use std::sync::Arc;

/// Most crates use about as many items of their libraries as they add, and few ids should share a cell.
const CELLS_PER_ITEM: usize = 8;

const EXTRA_CELLS: usize = 1024;

/// What decides a look-up. It has no bytes.
#[derive(Drop)]
pub(super) struct World {
    libraries: Snapshot<Vec<Arc<Library>>>,
    shared: Snapshot<Shared>,
    added: Snapshot<Vec<Item>>,
    by_id: Snapshot<LayeredIndex>,
}

impl World {
    #[inline]
    pub(super) fn of(
        libraries: &Vec<Arc<Library>>,
        shared: &Shared,
        added: &Vec<Item>,
        by_id: &LayeredIndex,
    ) -> Self
        ensures {
            seen result
            ≡ items_of libraries.now shared.now added.now by_id.now [] [] false
        }
    {
        World {
            libraries: Snapshot::of(libraries),
            shared: Snapshot::of(shared),
            added: Snapshot::of(added),
            by_id: Snapshot::of(by_id),
        }
    }
}

#[derive(Drop)]
struct Entry {
    id: ItemId,
    item: Item,
    position: usize,
}

impl Suits<World> for Entry {
    ghost suits = { λ world it. listing (seen world) it.id ≡ (Some it.position, Some it.item) };
}

/// The first item to be found keeps the cell. To a proof it is the items when it was made.
#[derive(Drop)]
pub(super) struct Cell {
    entry: Memo<World, Entry>,
}

impl Model for Cell {
    ghost { from Rattle.types.specs.Internal.World use seen };
    ghost { from Rattle.types.specs.Layout.Lookup use Items };

    ghost Value = { Items };

    ghost Cell = {
        λ entry. seen entry
    };
}

impl Cell {
    #[inline]
    fn vacant(world: &World) -> Self
        ensures { result ≡ seen world.now }
    {
        Cell {
            entry: Memo::new(world),
        }
    }

    #[inline]
    fn recall(&self, id: ItemId) -> Recalled<'_>
        ensures { IsRecalled self.now id result }
    {
        match self.entry.get() {
            Some(entry) if entry.id == id => Recalled::Item(entry.position, &entry.item),
            Some(_) => Recalled::Unknown,
            None => Recalled::Vacant(self),
        }
    }

    fn fill(&self, id: ItemId, position: usize, item: &Item)
        requires { listing self.now id ≡ (Some position, Some item.now) }
    {
        self.entry.fill(Entry {
            id,
            item: item.clone(),
            position,
        });
    }
}

pub(super) enum Recalled<'a> {
    Item(usize, &'a Item),
    Vacant(&'a Cell),
    Unknown,
}

/// Ids share the cells, which are none or a power of two.
#[derive(Drop)]
pub(super) struct Found {
    cells: Vec<Cell>,
}

impl Found {
    pub(super) fn none() -> Self
        ensures { (items : lookup.Items) → Agrees result.cells items }
    {
        Found { cells: Vec::new() }
    }

    /// For a crate that adds about this many items.
    pub(super) fn with_room(added: usize, world: &World) -> Self
        ensures { Agrees result.cells (seen world.now) }
    {
        let wanted = added
            .saturating_mul(CELLS_PER_ITEM)
            .saturating_add(EXTRA_CELLS);
        let count = wanted.checked_next_power_of_two().unwrap_or(0);
        let mut cells = Vec::with_capacity(count);
        for _ in 0..count {
            cells.push(Cell::vacant(world));
        }
        Found { cells }
    }

    #[inline]
    pub(super) fn clear(&mut self)
        ensures { (items : lookup.Items) → Agrees self.new.cells items }
    {
        if !self.cells.is_empty() {
            self.cells = Vec::new();
        }
    }

    /// After the id's item has changed.
    #[inline]
    pub(super) fn forget(&mut self, id: ItemId, world: &World)
        ensures {
            (other : ℕ)
            → (other ≡ id) ⊎ AgreesAt self.old.cells (seen world.now) other
            → AgreesAt self.new.cells (seen world.now) other
        }
    {
        let index = cell_index(id, self.cells.len());
        if index < self.cells.len() {
            self.cells[index] = Cell::vacant(world);
        }
    }

    #[inline]
    pub(super) fn recall(&self, id: ItemId) -> Recalled<'_>
        ensures {
            (items : lookup.Items)
            → AgreesAt self.now.cells items id
            → IsRecalled items id result
        }
    {
        match self.cells.get(cell_index(id, self.cells.len())) {
            Some(cell) => cell.recall(id),
            None => Recalled::Unknown,
        }
    }
}

#[inline]
fn cell_index(id: ItemId, count: usize) -> usize
    ensures { result ≡ cell_index id count }
{
    // The low bits of an id depend on too little of its path.
    (id.to_bits() / 0x1_0000_0000 & (count as u64).wrapping_sub(1)) as usize
}

impl Items {
    #[inline(never)]
    pub(super) fn search(&self, id: ItemId) -> Option<&Item>
        ensures { option_copied result ≡ item_at self.now id }
    {
        let item = self.at(self.position(id)?)?;
        if item.id() == id { Some(item) } else { None }
    }

    #[inline(always)]
    pub(super) fn search_listed(&self, id: ItemId) -> Option<(usize, &Item)>
        ensures found { option_map (λ it. it.1.now) result ≡ item_at self.now id }
        ensures listed {
            IfSome result λ it.
              (position_of self.now id ≡ Some it.0)
              × IsSome (at_position self.now it.0)
              × (it.0 < length self.now.shared + length self.now.added)
        }
    {
        let position = self.position(id)?;
        let item = self.at(position)?;
        if item.id() == id {
            Some((position, item))
        } else {
            None
        }
    }

    #[inline(never)]
    pub(super) fn search_once(&self, id: ItemId, cell: &Cell) -> Option<(usize, &Item)>
        requires { listing cell.now id ≡ listing self.now id }
        ensures found { option_map (λ it. it.1.now) result ≡ item_at self.now id }
        ensures listed {
            IfSome result λ it.
              (position_of self.now id ≡ Some it.0)
              × IsSome (at_position self.now it.0)
              × (it.0 < length self.now.shared + length self.now.added)
        }
    {
        let (position, item) = self.search_listed(id)?;
        cell.fill(id, position, item);
        Some((position, item))
    }
}
