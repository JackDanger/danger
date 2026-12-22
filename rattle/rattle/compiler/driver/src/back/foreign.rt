// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The headers of other crates' functions.

use crate::checked::name_of;
use crate::imports::Imported;
use crate::passes::{IllFormed, checked_header};
use crate::query::Passes;
use crate::scratch::SpareTested;
use base::ItemId;
use codegen::Named;
use limits::HEADERS_PER_TASK;
use mir::PackedFunction;
use parallel::Reached;
use pool::Pool;
use std::collections::HashMap;
use types::Tested;

type Found = Result<Option<Named<PackedFunction>>, IllFormed>;

/// Those that have been lowered. It lasts for one output, during which no item changes.
#[derive(Drop)]
pub struct ForeignHeaders {
    lowered: HashMap<ItemId, Found>,
}

impl ForeignHeaders {
    pub fn none() -> Self {
        ForeignHeaders {
            lowered: HashMap::new(),
        }
    }

    /// Lowers those of `ids` that no batch has.
    pub fn new(
        context: &Passes,
        spare: &SpareTested<'_>,
        imported: &Imported,
        mut ids: Vec<ItemId>,
        pool: &Pool,
    ) -> Self {
        Reached::with_capacity(0).keep_new(&mut ids);
        ids.retain(|id| context.batch_with(*id).is_none());

        let tasks = parallel::pieces(&ids, HEADERS_PER_TASK);
        let found = pool.map(&tasks, |task| lower_all(context, spare, imported, task));
        let mut lowered = HashMap::with_capacity(ids.len());
        for (id, header) in parallel::concat(found) {
            lowered.insert(id, header);
        }
        ForeignHeaders { lowered }
    }

    /// It lowers one that it lacks.
    pub fn get(
        &self,
        context: &Passes,
        tested: &mut Tested<'_>,
        imported: &Imported,
        id: ItemId,
    ) -> Found {
        match self.lowered.get(&id) {
            Some(Ok(found)) => Ok(found.clone()),
            Some(Err(IllFormed)) => Err(IllFormed),
            None => lower_one(context, tested, imported, id, &mut lower::Scratch::new()),
        }
    }
}

fn lower_all(
    context: &Passes,
    spare: &SpareTested<'_>,
    imported: &Imported,
    ids: &[ItemId],
) -> Vec<(ItemId, Found)> {
    let (mut tested, mut scratch) = (spare.take(), lower::Scratch::new());
    let mut lowered = Vec::with_capacity(ids.len());
    for &id in ids {
        let found = lower_one(context, &mut tested, imported, id, &mut scratch);
        lowered.push((id, found));
    }
    spare.give_back(tested);
    lowered
}

/// A `const fn` comes with its body.
fn revealed_header(imported: &Imported, id: ItemId) -> Option<Named<PackedFunction>> {
    match imported.body(id) {
        Some(it) => Some(Named::new(id, it.name().clone(), codegen::without_body(it.item()))),
        None => imported.header(id).cloned(),
    }
}

fn lower_one(
    context: &Passes,
    tested: &mut Tested<'_>,
    imported: &Imported,
    id: ItemId,
    scratch: &mut lower::Scratch,
) -> Found {
    let definitions = &context.scope.definitions;
    let items = definitions.items();
    let Some(item) = items.find(id) else {
        return Ok(revealed_header(imported, id));
    };
    if items.hides_in(item.table()) {
        return Ok(revealed_header(imported, id));
    }
    if definitions.is_local(id) && !item.is_linked() {
        return Ok(None);
    }

    let Some(found) = checked_header(tested, id, scratch)? else {
        return Ok(None);
    };
    Ok(Some(Named::new(id, name_of(items, &[], id), found)))
}
