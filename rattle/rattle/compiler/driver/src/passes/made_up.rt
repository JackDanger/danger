// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses a crate in which a made-up part, such as a closure or a string, has another path's id.
//!
//! Name resolution does that for every other path, but it doesn't see these.

use crate::checked::Checked;
use crate::error::{Error, Failure};
use crate::scope::Scope;
use base::ItemId;
use elaborate::Elaborated;
use foreign::Crossing;
use std::collections::HashMap;
use std::sync::Arc;
use traits::Impls;
use types::{Item, ItemKind, Items, REAL, RETURNED};

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Claim {
    id: ItemId,
    /// The item that the part was made for.
    owner: ItemId,
}

/// Those that an item has by its header alone.
pub(super) fn ids_in_header(item: &Item) -> Vec<ItemId> {
    let mut ids = Vec::new();
    if Crossing::is_needed(item) {
        ids.push(Crossing::constant_of(item.id()));
    }
    if matches!(item.kind(), ItemKind::Function(it) if it.is_asm()) {
        ids.push(item.id().child(body::ASM_CODE));
    }
    ids
}

/// `has_value` says whether the body is to be computed.
pub(super) fn ids_in_body(
    items: &Items,
    owner: ItemId,
    elaborated: &Elaborated,
    has_value: bool,
) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for local in elaborated.items() {
        // A body has its own version of a constant's static, and of the type that it returns.
        if local.name() != lower::VALUE
            && !matches!(items.find(local.id()), Some(item) if item.path() == local.path())
        {
            ids.push(local.id());
            ids.append(&mut ids_in_header(local));
        }
    }
    for local in elaborated.items() {
        if local.is_hidden() {
            ids.push(local.id().child(REAL));
        }
    }
    for &(hidden, _) in elaborated.real_witnesses() {
        if !ids.contains(&hidden.child(REAL)) {
            ids.push(hidden.child(REAL));
        }
    }
    for string in elaborated.strings() {
        ids.push(string.0);
    }
    if has_value {
        ids.push(lower::value_id(owner));
    }

    // These are claimed already, but one owner's claims are compared only if they are made together.
    if let Some(item) = items.find(owner) {
        ids.append(&mut ids_in_header(item));
    }
    ids
}

/// Checks one owner's ids against each other and against the items. [`Claims::check`] does the rest.
pub(super) fn claim(
    items: &Items,
    owner: ItemId,
    mut ids: Vec<ItemId>,
    reads: &mut Option<Vec<ItemId>>,
    claims: &mut Vec<Claim>,
) -> Result<(), Failure> {
    if let Some(reads) = reads {
        reads.extend_from_slice(&ids);
    }

    ids.sort_unstable();
    let mut previous = None;
    for &id in &ids {
        if previous == Some(id) || items.find(id).is_some() || Impls::is_reserved(id) {
            return Err(collision(owner));
        }
        claims.push(Claim { id, owner });
        previous = Some(id);
    }
    Ok(())
}

pub fn check_built_ins(items: &Items) -> Result<(), Failure> {
    for id in lower::built_in_ids(items) {
        if items.find(id).is_some() {
            return Err(collision(id));
        }
    }
    Ok(())
}

/// Some ids have a meaning even if no path has them.
pub(super) fn check_reserved(items: &Items, item: &Item) -> Result<(), Failure> {
    // The runtime's statics have some of these too.
    if Impls::is_reserved(item.id()) {
        return Err(collision(item.id()));
    }

    // A function's `impl Trait` is known by its id.
    if let Some(id) = item.returned_type()
        && let Some(ty) = items.find(id)
        && !ty.is_child(item.id(), RETURNED)
    {
        return Err(collision(item.id()));
    }
    Ok(())
}

/// Every claim so far, so that an edit pays only for the batches that it changes.
#[derive(Drop)]
pub struct Claims {
    owners: HashMap<ItemId, ItemId>,
    batches: HashMap<ItemId, Arc<Checked>>,
    /// Whether it has had every batch's.
    is_whole: bool,
    /// How many ids it had when they last passed. The number only grows.
    passed: Option<usize>,
}

impl Claims {
    pub fn new() -> Self {
        Claims {
            owners: HashMap::new(),
            batches: HashMap::new(),
            is_whole: false,
            passed: None,
        }
    }

    pub fn has(&self, id: ItemId) -> bool {
        self.owners.contains_key(&id)
    }

    /// Checks each owner's ids against the other owners', the built-in items', the codegen interfaces', and
    /// those of modules and macros.
    pub fn check(
        &mut self,
        scope: &Scope,
        ids: &[ItemId],
        batches: &[Arc<Checked>],
    ) -> Result<(), Failure> {
        if self.add(scope, ids, batches).is_ok() {
            return Ok(());
        }

        // An edit may have removed one of the two parts.
        *self = Claims::new();
        self.add(scope, ids, batches)
    }

    /// Call this before the scope changes.
    pub fn forget_passing(&mut self) {
        self.passed = None;
    }

    /// Call this after a check of all the batches.
    pub fn note_whole(&mut self) {
        self.is_whole = true;
    }

    /// The same check, where only these batches have changed since one of all. If it fails, only that
    /// can tell why.
    pub fn add_edited(&mut self, scope: &Scope, ids: &[ItemId], batches: &[Arc<Checked>]) -> bool {
        let (imported, mut fresh) = (&scope.computing.imported, Vec::new());
        for batch in batches {
            fresh.extend(batch.claims.iter().map(|it| it.id));
        }
        fresh.retain(|id| !self.owners.contains_key(id));

        if !fresh.is_empty() {
            let built_in = lower::built_in_ids(scope.definitions.items());
            self.is_whole &= fresh.iter().all(|id| {
                !built_in.contains(id)
                    && imported.declaration(*id).is_none()
                    && imported.header(*id).is_none()
                    && scope.definitions.path_of(*id).is_none()
            });
        }
        for (id, batch) in ids.iter().zip(batches.iter()) {
            self.is_whole &= self.add_batch(*id, batch).is_ok();
        }
        self.is_whole
    }

    fn add(
        &mut self,
        scope: &Scope,
        ids: &[ItemId],
        batches: &[Arc<Checked>],
    ) -> Result<(), Failure> {
        add_all(&scope.computing.claims, &mut self.owners)?;
        for (id, batch) in ids.iter().zip(batches.iter()) {
            self.add_batch(*id, batch)?;
        }

        if self.passed == Some(self.owners.len()) {
            return Ok(());
        }

        let mut others = scope.computing.imported.ids_for(&self.owners);
        others.append(&mut lower::built_in_ids(scope.definitions.items()));
        others.append(&mut scope.definitions.other_paths_for(&self.owners));
        for id in others {
            if let Some(owner) = self.owners.get(&id) {
                return Err(collision(*owner));
            }
        }
        self.passed = Some(self.owners.len());
        Ok(())
    }

    fn add_batch(&mut self, id: ItemId, batch: &Arc<Checked>) -> Result<(), Failure> {
        if !matches!(self.batches.get(&id), Some(old) if Arc::ptr_eq(old, batch)) {
            add_all(&batch.claims, &mut self.owners)?;
            self.batches.insert(id, batch.clone());
        }
        Ok(())
    }
}

/// For a crate whose constants fail, and so has no batches.
pub fn check_owners(claims: &[Claim]) -> Result<(), Failure> {
    add_all(claims, &mut HashMap::new())
}

/// An owner claims its ids again each time that it is checked.
fn add_all(claims: &[Claim], owners: &mut HashMap<ItemId, ItemId>) -> Result<(), Failure> {
    for &Claim { id, owner } in claims {
        if matches!(owners.get(&id), Some(other) if *other != owner) {
            return Err(collision(owner));
        }
        owners.insert(id, owner);
    }
    Ok(())
}

fn collision(owner: ItemId) -> Failure {
    Failure::at_item(owner, Error::Resolve(resolve::Error::IdCollision))
}
