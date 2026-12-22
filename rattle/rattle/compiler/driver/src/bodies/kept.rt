// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same MIR after an edit, and how it differs.

use super::{add_crossings_among, hint, items_of};
use crate::Session;
use crate::checked::Checked;
use crate::error::Diagnostic;
use base::ItemId;
use foreign::Crossing;
use mir_library::{Bodies, Change, Declared, Defined, changes_since};
use pool::Pool;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use types::Items;

/// What each batch gave last time, by its first item.
#[derive(Drop)]
pub struct KeptBodies {
    batches: HashMap<ItemId, Arc<Given>>,
    /// Those of no item.
    others: Vec<Arc<Given>>,
    in_order: Vec<Arc<Given>>,
    /// Those of the roots that cross to foreign code.
    crossings: Vec<ItemId>,
    /// The ids of the constants that would make the functions cross.
    constants: HashSet<ItemId>,
}

/// How a crate's MIR has changed, and all of it but its items.
#[derive(Drop)]
pub struct Edited {
    pub removed: Bodies,
    pub added: Bodies,
    pub changes: Vec<Change>,
    pub rest: Bodies,
}

#[derive(Drop)]
struct Given {
    batch: Arc<Checked>,
    items: Bodies,
}

impl KeptBodies {
    pub fn new() -> Self {
        KeptBodies {
            batches: HashMap::new(),
            others: Vec::new(),
            in_order: Vec::new(),
            crossings: Vec::new(),
            constants: HashSet::new(),
        }
    }

    /// All the items, in the order of [`Session::bodies`].
    pub fn items(&self) -> (Vec<Defined>, Vec<Declared>) {
        joined(&self.in_order)
    }

    fn given_by(&self, batch: &Arc<Checked>, items: &Items) -> Arc<Given> {
        if let Some(old) = key_of(batch).and_then(|key| self.batches.get(&key))
            && Arc::ptr_eq(&old.batch, batch)
            && has_hints(batch, old.items.functions(), items)
        {
            return old.clone();
        }
        let (functions, declarations) = items_of(batch, items);
        Arc::new(Given {
            batch: batch.clone(),
            items: Bodies::new(functions, declarations, Vec::new()),
        })
    }

    /// The same, if each batch has stayed in its place. Only those that were set can have other hints.
    fn replace_some(
        &mut self,
        ids: &[ItemId],
        batches: &[Arc<Checked>],
        touched: &HashSet<ItemId>,
        items: &Items,
    ) -> Option<(Bodies, Bodies)> {
        if batches.len() != self.in_order.len() {
            return None;
        }
        let mut replaced = Vec::with_capacity(batches.len());
        for ((id, batch), old) in ids.iter().zip(batches.iter()).zip(self.in_order.iter()) {
            if Arc::ptr_eq(&old.batch, batch) && !touched.contains(id) {
                replaced.push(None);
                continue;
            }
            let key = key_of(batch).filter(|it| key_of(&old.batch) == Some(*it))?;
            replaced.push(Some((key, self.given_by(batch, items))));
        }

        let (mut removed, mut added) = (Vec::new(), Vec::new());
        for (old, new) in self.in_order.iter_mut().zip(replaced) {
            if let Some((key, new)) = new
                && !Arc::ptr_eq(old, &new)
            {
                self.batches.insert(key, new.clone());
                added.push(new.clone());
                removed.push(std::mem::replace(old, new));
            }
        }
        Some((as_one(&removed), as_one(&added)))
    }

    /// An item may have moved to another batch.
    fn replace(&mut self, all: Vec<Arc<Given>>) -> (Bodies, Bodies) {
        let mut left = std::mem::replace(&mut self.batches, HashMap::with_capacity(all.len()));
        let mut removed = std::mem::replace(&mut self.others, Vec::new());
        let mut added = Vec::new();
        for given in &all {
            let Some(key) = key_of(&given.batch) else {
                added.push(given.clone());
                self.others.push(given.clone());
                continue;
            };
            if matches!(left.get(&key), Some(old) if Arc::ptr_eq(old, given)) {
                left.remove(&key);
            } else {
                added.push(given.clone());
            }
            self.batches.insert(key, given.clone());
        }
        removed.extend(left.values().map(|it| it.clone()));
        self.in_order = all;
        (as_one(&removed), as_one(&added))
    }

    /// They follow from the items' ids.
    fn renew_crossings(&mut self, added: &Bodies, changes: &[Change]) {
        let mut functions = HashSet::new();
        for function in added.functions() {
            functions.insert(function.id);
            self.constants.insert(Crossing::constant_of(function.id));
        }
        if changes.iter().any(|it| !it.is_only_body
            && (functions.contains(&it.id) || self.may_cross(it.id)))
        {
            self.crossings = crossings_in(&self.in_order);
        }
    }

    fn may_cross(&self, id: ItemId) -> bool {
        self.constants.contains(&id) || self.crossings.contains(&id)
    }
}

impl Session {
    /// Like [`Self::bodies`], since the last call that succeeded.
    pub fn bodies_again(
        &mut self,
        kept: &mut KeptBodies,
        pool: &Pool,
    ) -> Result<Edited, Vec<Diagnostic>> {
        let batches = self.check_layouts(pool)?;
        let interface = self.current_interface(false, pool);
        let (mut roots, _) = self.named_roots(&interface, pool)?;

        let (ids, touched) = (self.all_batches(), self.lasting.renew_given());
        let some = match &touched {
            Some(touched) => kept.replace_some(&ids, &batches, touched, self.items()),
            None => None,
        };
        let (removed, added) = match some {
            Some(replaced) => replaced,
            None => {
                let (earlier, items) = (&*kept, self.items());
                let all = pool.map(&batches, |batch| earlier.given_by(batch, items));
                kept.replace(all)
            }
        };
        let changes = changes_since(&removed, &added);
        kept.renew_crossings(&added, &changes);
        roots.extend_from_slice(&kept.crossings);
        Ok(Edited {
            removed,
            added,
            changes,
            rest: self.with_externs(Vec::new(), Vec::new(), roots),
        })
    }
}

fn key_of(batch: &Checked) -> Option<ItemId> {
    Some(batch.parts.first()?.id)
}

/// An attribute can change while the MIR stays the same.
fn has_hints(batch: &Checked, functions: &[Defined], items: &Items) -> bool {
    let mut position = 0usize;
    'parts: for part in &batch.parts {
        'functions: while position < part.functions.end
            && let Some(function) = functions.get(position)
        {
            let now = hint(function.id, part.id, items);
            if !matches!(&function.source, Some(it) if it.summary.hint == now) {
                return false;
            }
            position += 1;
        }
    }
    true
}

fn crossings_in(all: &[Arc<Given>]) -> Vec<ItemId> {
    let (mut declared, mut crossings) = (HashSet::new(), Vec::new());
    'declarations: for given in all {
        declared.extend(given.items.declarations().iter().map(|it| it.id));
    }
    'functions: for given in all {
        add_crossings_among(given.items.functions(), &declared, &mut crossings);
    }
    crossings
}

fn as_one(all: &[Arc<Given>]) -> Bodies {
    let (functions, declarations) = joined(all);
    Bodies::new(functions, declarations, Vec::new())
}

fn joined(all: &[Arc<Given>]) -> (Vec<Defined>, Vec<Declared>) {
    let (mut functions, mut declarations) = (Vec::new(), Vec::new());
    for given in all {
        functions.extend(given.items.functions().iter().map(|it| it.clone()));
        declarations.extend(given.items.declarations().iter().map(|it| it.clone()));
    }
    (functions, declarations)
}
