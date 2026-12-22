// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order in which a verdict links the layers. A wrong one fails to check.

use crate::{Error, Theorem};
use base::{ItemId, Name};
use codegen::Named;
use std::collections::{BTreeMap, BTreeSet};

/// A crate, and a chain of uses from one of its items to another crate's.
pub type Chain = (Name, Vec<Name>);

/// Puts each layer after those that it imports from, and otherwise keeps their order. Each has its old position.
#[never_panics]
pub fn stack(layers: &[Theorem]) -> Result<Vec<(usize, &Theorem)>, Vec<Error>> {
    let owners = Owners::new(layers);
    owners.check_defined(layers)?;
    let mut waiting = BTreeMap::new();
    for (index, layer) in layers.iter().enumerate() {
        waiting.insert(index, owners.waiting(index, layer));
    }

    let mut stacked = Vec::new();
    while let Some(index) = first_ready(&waiting)
        && let Some(ready) = waiting.remove(&index)
    {
        stacked.push((index, ready.layer));
    }
    if waiting.is_empty() {
        Ok(stacked)
    } else {
        Err(vec![Error::NeedsItself(owners.cycle_in(&waiting))])
    }
}

#[derive(Drop)]
struct Waiting<'a> {
    layer: &'a Theorem,
    /// Each layer that it imports from, with one such import.
    below: BTreeMap<usize, ItemId>,
}

type AllWaiting<'a> = BTreeMap<usize, Waiting<'a>>;

#[never_panics]
fn first_ready(waiting: &AllWaiting<'_>) -> Option<usize> {
    for (index, it) in waiting {
        if blocker(it, waiting).is_none() {
            return Some(*index);
        }
    }
    None
}

#[never_panics]
fn blocker(blocked: &Waiting<'_>, waiting: &AllWaiting<'_>) -> Option<(usize, ItemId)> {
    for (index, import) in &blocked.below {
        if waiting.contains_key(index) {
            return Some((*index, *import));
        }
    }
    None
}

/// The layer and the name of each item.
#[derive(Drop)]
struct Owners<'a> {
    functions: BTreeMap<ItemId, (usize, &'a Name)>,
    declarations: BTreeMap<ItemId, (usize, &'a Name)>,
}

impl<'a> Owners<'a> {
    #[never_panics]
    fn new(layers: &'a [Theorem]) -> Self {
        let (mut functions, mut declarations) = (BTreeMap::new(), BTreeMap::new());
        for (index, it) in layers.iter().enumerate() {
            add_all(index, it.mir.functions(), &mut functions);
            add_all(index, it.mir.declarations(), &mut declarations);
            for (id, name) in it.inherited.as_slice() {
                functions.insert(*id, (index, name));
            }
        }
        Owners {
            functions,
            declarations,
        }
    }

    #[never_panics]
    fn find(&self, id: ItemId) -> Option<&(usize, &'a Name)> {
        self.functions.get(&id).or(self.declarations.get(&id))
    }

    #[never_panics]
    fn check_defined(&self, layers: &[Theorem]) -> Result<(), Vec<Error>> {
        for declaring in layers {
            for (id, name) in declaring.linked.as_slice() {
                let is_used = |it: &Theorem| it.used.as_slice().iter().any(|need| need.0 == *id);
                if self.find(*id).is_none() && layers.iter().any(is_used) {
                    return Err(vec![Error::NotDefined(name.clone())]);
                }
            }
        }
        Ok(())
    }

    /// It remembers the nearest function, which explains more than a type would.
    #[never_panics]
    fn waiting(&self, own: usize, layer: &'a Theorem) -> Waiting<'a> {
        let mut below = BTreeMap::new();
        for owners in [&self.declarations, &self.functions] {
            for (id, _) in layer.used.as_slice().iter().rev() {
                if let Some((index, _)) = owners.get(id)
                    && *index != own
                {
                    below.insert(*index, *id);
                }
            }
        }
        Waiting { layer, below }
    }

    /// It starts at a lower layer. Each of these layers waits for another.
    #[never_panics]
    fn cycle_in(&self, waiting: &AllWaiting<'a>) -> Vec<Chain> {
        let (mut next, mut seen) = (waiting.keys().next().copied(), BTreeSet::new());
        while let Some(index) = next
            && seen.insert(index)
            && let Some((_, below, _)) = step(index, waiting)
        {
            next = Some(below);
        }

        let (mut before, mut after, mut seen) = (Vec::new(), Vec::new(), BTreeSet::new());
        while let Some(index) = next
            && seen.insert(index)
            && let Some((layer, below, import)) = step(index, waiting)
        {
            if layer.lower.is_some() || !after.is_empty() {
                after.push(self.chain(layer, import));
            } else {
                before.push(self.chain(layer, import));
            }
            next = Some(below);
        }
        after.append(&mut before);
        after
    }

    #[never_panics]
    fn chain(&self, layer: &'a Theorem, import: ItemId) -> Chain {
        let mut users: BTreeMap<ItemId, ItemId> = BTreeMap::from_iter(
            layer.used.as_slice().iter().copied(),
        );
        let (mut names, mut next) = (Vec::new(), Some(import));
        while let Some(id) = next {
            if let Some((_, name)) = self.find(id) {
                names.push(Name::new(name.as_str()));
            }
            next = users.remove(&id);
        }
        names.reverse();
        (layer.krate.clone(), names)
    }
}

#[never_panics]
fn step<'a>(index: usize, waiting: &AllWaiting<'a>) -> Option<(&'a Theorem, usize, ItemId)> {
    let blocked = waiting.get(&index)?;
    let (below, import) = blocker(blocked, waiting)?;
    Some((blocked.layer, below, import))
}

#[never_panics]
fn add_all<'a, T>(
    index: usize,
    items: &'a [Named<T>],
    owners: &mut BTreeMap<ItemId, (usize, &'a Name)>,
) {
    for it in items {
        owners.insert(it.id(), (index, it.name()));
    }
}
