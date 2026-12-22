// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loading for a process that builds again and again. It loads only what an edit adds or changes.

use crate::bodies::{Bodies, Declared, Defined, Visible};
use crate::changes::{Change, are_same, changes_since};
use crate::reached::{LoadError, add_foreign_ids, add_needed};
use crate::stock::Stock;
use crate::stored::StoredBodies;
use base::{ItemId, ItemIndex, Name};
use std::collections::HashSet;
use std::sync::Arc;

/// What a crate exports, for all the crates above it.
#[derive(Drop)]
pub struct Offer {
    held: Held,
    /// Those of the functions, and then of the declarations.
    ids: Vec<ItemId>,
    positions: ItemIndex,
    /// An id that two of its items have.
    clash: Option<ItemId>,
}

#[derive(Drop)]
enum Held {
    Made(Bodies),
    Stored(StoredBodies),
}

impl Offer {
    pub fn made(export: Bodies) -> Self {
        let mut ids: Vec<ItemId> = export.functions().iter().map(|it| it.id).collect();
        ids.extend(export.declarations().iter().map(|it| it.id));
        Offer::new(Held::Made(export), ids)
    }

    pub fn stored(export: StoredBodies) -> Self {
        let mut ids: Vec<ItemId> = export.functions().iter().map(|it| it.id).collect();
        ids.extend(export.declarations().iter().map(|it| it.id));
        Offer::new(Held::Stored(export), ids)
    }

    fn new(held: Held, ids: Vec<ItemId>) -> Self {
        let (mut positions, mut clash) = (ItemIndex::new(), None);
        positions.reserve(ids.len());
        for position in 0..ids.len() {
            let id = ids[position];
            clash = clash.or(positions.get(id).map(|_| id));
            positions.insert(id, position);
        }
        Offer {
            held,
            ids,
            positions,
            clash,
        }
    }

    /// It is `None` if it was read from a file.
    pub fn bodies(&self) -> Option<&Bodies> {
        match &self.held {
            Held::Made(bodies) => Some(bodies),
            Held::Stored(_) => None,
        }
    }

    pub(crate) fn has(&self, id: ItemId) -> bool {
        self.positions.get(id).is_some()
    }

    pub(crate) fn has_copy_of(&self, function: &Defined) -> bool {
        let found = self.function(function.id).ok().flatten();
        found.is_some_and(|it| it.equals(function))
    }

    fn function(&self, id: ItemId) -> Result<Option<Defined>, LoadError> {
        let Some(position) = self.positions.get(id) else {
            return Ok(None);
        };
        match &self.held {
            Held::Made(bodies) => Ok(bodies.functions().get(position).cloned()),
            Held::Stored(stored) => match stored.functions().get(position) {
                Some(it) => it.load().map(Some).map_err(|_| damaged(it.name.as_str())),
                None => Ok(None),
            },
        }
    }

    fn declaration(&self, id: ItemId) -> Result<Option<Declared>, LoadError> {
        let Some(position) = self.positions.get(id) else {
            return Ok(None);
        };
        match &self.held {
            Held::Made(bodies) => {
                let (all, first) = (bodies.declarations(), bodies.functions().len());
                Ok(after(all, first, position).cloned())
            }
            Held::Stored(stored) => {
                let (all, first) = (stored.declarations(), stored.functions().len());
                match after(all, first, position) {
                    Some(it) => it.load().map(Some).map_err(|_| damaged(it.name.as_str())),
                    None => Ok(None),
                }
            }
        }
    }

    fn foreign_names(&self) -> &[Name] {
        match &self.held {
            Held::Made(bodies) => bodies.foreign(),
            Held::Stored(stored) => stored.foreign(),
        }
    }

    fn linked_functions(&self) -> &[Defined] {
        match &self.held {
            Held::Made(bodies) => bodies.linked(),
            Held::Stored(stored) => stored.linked(),
        }
    }
}

/// The positions of `list` start at `first`.
fn after<T>(list: &[T], first: usize, position: usize) -> Option<&T> {
    list.get(position.checked_sub(first)?)
}

fn damaged(name: &str) -> LoadError {
    LoadError::Damaged(Name::new(name))
}

/// It has all that `load_reached` would give a crate, and may have more of the same offers.
#[derive(Drop)]
pub struct Loaded {
    offers: Vec<Arc<Offer>>,
    stock: Stock,
    /// They were looked for, and no offer has them.
    absent: HashSet<ItemId>,
}

impl Loaded {
    pub fn new(own: &Stock, offers: Vec<Arc<Offer>>) -> Result<Self, LoadError> {
        check_ids(&offers)?;
        let mut reached = Loaded {
            stock: empty_stock(&offers),
            offers,
            absent: HashSet::new(),
        };
        reached.load_from(own, own.wanted(), &mut Vec::new())?;
        Ok(reached)
    }

    pub fn is_from(&self, offers: &[Arc<Offer>]) -> bool {
        let mut pairs = self.offers.iter().zip(offers.iter());
        self.offers.len() == offers.len() && pairs.all(|(a, b)| Arc::ptr_eq(a, b))
    }

    /// `edited` says how `own` has changed. This gives what has changed here, or `None` if that
    /// isn't known. After an error, it is of no further use.
    pub fn update(
        &mut self,
        own: &Stock,
        edited: &[Change],
        offers: Vec<Arc<Offer>>,
    ) -> Result<Option<Vec<Change>>, LoadError> {
        let Some(offered) = changes_between(&self.offers, &offers)? else {
            *self = Loaded::new(own, offers)?;
            return Ok(None);
        };
        self.offers = offers;

        let (mut pending, mut changed) = (wanted_after(own, edited), Vec::new());
        for change in offered {
            if self.forget(change.id) {
                pending.push(change.id);
                changed.push(change);
            }
        }
        let mut added = Vec::new();
        self.load_from(own, pending, &mut added)?;

        let known: HashSet<ItemId> = changed.iter().map(|it| it.id).collect();
        added.retain(|id| !known.contains(id));
        changed.extend(added.iter().map(|id| Change::whole(*id)));
        Ok(Some(changed))
    }

    pub fn stock(&self) -> &Stock {
        &self.stock
    }

    /// Says whether it had been looked for.
    fn forget(&mut self, id: ItemId) -> bool {
        self.stock.remove_item(id) || self.absent.remove(&id)
    }

    fn load_from(
        &mut self,
        own: &Stock,
        mut pending: Vec<ItemId>,
        added: &mut Vec<ItemId>,
    ) -> Result<(), LoadError> {
        add_foreign_ids(own.foreign_names(), &mut pending);
        add_foreign_ids(self.stock.foreign_names(), &mut pending);
        while let Some(id) = pending.pop() {
            if !self.was_looked_for(id) && self.look_for(id, &mut pending)? {
                added.push(id);
            }
        }
        Ok(())
    }

    fn was_looked_for(&self, id: ItemId) -> bool {
        self.absent.contains(&id) || self.stock.has(id)
    }

    /// Says whether an offer has it.
    fn look_for(&mut self, id: ItemId, pending: &mut Vec<ItemId>) -> Result<bool, LoadError> {
        let Some(offer) = self.offers.iter().find(|it| it.has(id)) else {
            self.absent.insert(id);
            return Ok(false);
        };
        if let Some(function) = offer.function(id)? {
            function.add_mentioned(Visible::Generic, pending);
            self.stock.add_function(function);
        } else if let Some(declared) = offer.declaration(id)? {
            add_needed(&declared, pending);
            self.stock.add_declaration(declared);
        }
        Ok(true)
    }
}

fn check_ids(offers: &[Arc<Offer>]) -> Result<(), LoadError> {
    let mut seen = ItemIndex::new();
    'offers: for offer in offers {
        seen.reserve(offer.ids.len());
        'ids: for &id in &offer.ids {
            if seen.get(id).is_some() {
                return Err(LoadError::SameId(id));
            }
            seen.insert(id, 0);
        }
    }
    Ok(())
}

/// It is `None` unless each offer is the same, or differs only in its items.
fn changes_between(
    old: &[Arc<Offer>],
    new: &[Arc<Offer>],
) -> Result<Option<Vec<Change>>, LoadError> {
    if old.len() != new.len() {
        return Ok(None);
    }
    let mut all = Vec::new();
    for (before, after) in old.iter().zip(new.iter()) {
        if Arc::ptr_eq(before, after) {
            continue;
        }
        let (Some(a), Some(b)) = (before.bodies(), after.bodies()) else {
            return Ok(None);
        };
        if a.foreign() != b.foreign() || !are_same(a.linked(), b.linked()) {
            return Ok(None);
        }
        if let Some(id) = after.clash {
            return Err(LoadError::SameId(id));
        }
        all.append(&mut changes_since(a, b));
    }
    check_changed(new, &all)?;
    Ok(Some(all))
}

fn check_changed(offers: &[Arc<Offer>], changed: &[Change]) -> Result<(), LoadError> {
    for change in changed {
        if offers.iter().filter(|it| it.has(change.id)).count() > 1 {
            return Err(LoadError::SameId(change.id));
        }
    }
    Ok(())
}

/// The part of what it wants that may be new.
fn wanted_after(own: &Stock, edited: &[Change]) -> Vec<ItemId> {
    let mut wanted = Vec::new();
    for change in edited {
        wanted.push(change.id);
        own.add_reachable_from(change.id, Visible::All, &mut wanted);
    }
    wanted
}

fn empty_stock(offers: &[Arc<Offer>]) -> Stock {
    let (mut foreign, mut linked) = (Vec::new(), Vec::new());
    for offer in offers {
        foreign.append(&mut offer.foreign_names().to_vec());
        linked.append(&mut offer.linked_functions().to_vec());
    }
    Stock::new(foreign, linked)
}
