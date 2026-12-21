// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses an id that two items have, since the logic knows an item only by its id.
//!
//! The command refuses two paths with one id, but across crates only in a verdict. This refuses two items
//! with one path, and an id that a dependency's contracts also have.

use crate::{Contracts, Error, Theorem};
use base::{ItemId, Name};
use codegen::Unit;
use resolve::Definitions;
use std::collections::{BTreeMap, BTreeSet};

/// Compares the crate's items and MIR, its dependencies' interfaces and these contracts. A linked item
/// counts as the declaring crate's.
#[never_panics]
pub fn check_crate(
    definitions: &Definitions,
    mir: &Unit,
    contracts: &[Contracts],
) -> Result<(), Vec<Error>> {
    check_distinct(definitions.krate(), mir.ids())?;

    let mut owners = Owners::new();
    for item in definitions.items().all() {
        owners.add(item.krate(), item.id())?;

        // Its value is looked for by this id, even if no static holds it.
        if item.constant().is_some() {
            owners.add(item.krate(), lower::value_id(item.id()))?;
        }
    }

    let added = definitions.items().added().iter();
    let defined: Vec<ItemId> = added.filter_map(|it| it.defines()).collect();
    for id in &mir.ids() {
        if !defined.contains(id) {
            owners.add(definitions.krate(), *id)?;
        }
    }

    for it in contracts {
        for id in it.ids() {
            owners.add(it.krate(), id)?;
        }
    }
    Ok(())
}

/// Outside the library, only a linked item's path can be in two crates.
#[never_panics]
pub fn check_program(theorems: &[Theorem]) -> Result<(), Vec<Error>> {
    for it in theorems {
        for (id, name) in it.linked.as_slice() {
            let mut definers = theorems
                .iter()
                .filter(|other| defined_by(other).contains(id));
            if let (Some(first), Some(second)) = (definers.next(), definers.next()) {
                let (first, second) = (first.krate.clone(), second.krate.clone());
                return Err(vec![Error::DefinedTwice(first, second, name.clone())]);
            }
        }
    }
    Ok(())
}

/// Whether they are proved or left out.
#[never_panics]
fn defined_by(theorem: &Theorem) -> Vec<ItemId> {
    let mut ids = theorem.mir.ids();
    ids.extend(theorem.left_out.as_slice().iter().map(|item| item.id()));
    ids
}

#[never_panics]
fn check_distinct(krate: &str, ids: Vec<ItemId>) -> Result<(), Vec<Error>> {
    let mut seen = BTreeSet::new();
    for id in ids {
        if !seen.insert(id) {
            return Err(vec![Error::SameId(Name::new(krate), Name::new(krate), id)]);
        }
    }
    Ok(())
}

#[derive(Drop)]
struct Owners<'a> {
    crates: BTreeMap<ItemId, &'a str>,
}

impl<'a> Owners<'a> {
    #[never_panics]
    fn new() -> Self {
        Owners {
            crates: BTreeMap::new(),
        }
    }

    #[never_panics]
    fn add(&mut self, krate: &'a str, id: ItemId) -> Result<(), Vec<Error>> {
        match self.crates.insert(id, krate) {
            Some(other) if other != krate => Err(
                vec![Error::SameId(Name::new(other), Name::new(krate), id)],
            ),
            _ => Ok(()),
        }
    }
}
