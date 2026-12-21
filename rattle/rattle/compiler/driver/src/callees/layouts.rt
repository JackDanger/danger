// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lays out types in rounds, each against those that are finished.

use crate::back::own_mir::OwnMir;
use base::{ItemId, ItemIndex};
use layout::{Item, Items};
use limits::{CompilationConfig, HEADERS_PER_TASK, MAX_PARALLEL_ROUNDS};
use pool::Pool;

#[derive(Drop)]
pub struct Finished {
    items: Vec<Box<Item>>,
    positions: ItemIndex,
    limits: CompilationConfig,
}

impl<'a> Items<'a> for &'a Finished {
    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        let finished: &'a Finished = *self;
        Some(finished.items.get(finished.positions.get(id)?)?)
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.limits
    }
}

impl Finished {
    fn add(&mut self, done: Vec<(ItemId, Box<Item>)>) {
        for (id, item) in done {
            self.positions.insert(id, self.items.len());
            self.items.push(item);
        }
    }
}

/// Also gives those that are left, since they contain themselves, nest deeply or need an impl.
pub fn lay_out(own: &OwnMir<'_>, mut pending: Vec<ItemId>, pool: &Pool) -> (Finished, Vec<ItemId>) {
    let mut finished = Finished {
        items: Vec::with_capacity(pending.len()),
        positions: ItemIndex::new(),
        limits: own.session.passes.limits,
    };
    finished.positions.reserve(pending.len());

    for _round in 0..MAX_PARALLEL_ROUNDS {
        let count = pending.len();
        let tried = round(own, &finished, &pending, pool);
        pending.clear();
        for (done, waiting) in tried {
            finished.add(done);
            pending.extend_from_slice(&waiting);
        }
        if pending.len() == count {
            break;
        }
    }
    (finished, pending)
}

type Tried = (Vec<(ItemId, Box<Item>)>, Vec<ItemId>);

fn round(own: &OwnMir<'_>, finished: &Finished, pending: &[ItemId], pool: &Pool) -> Vec<Tried> {
    pool.map(&parallel::tasks(pool, pending, HEADERS_PER_TASK), |task| {
        try_all(own, finished, task)
    })
}

fn try_all(own: &OwnMir<'_>, finished: &Finished, ids: &[ItemId]) -> Tried {
    let (mut done, mut waiting) = (Vec::new(), Vec::new());
    for &id in ids {
        match try_one(own, finished, id) {
            Some(item) => done.push((id, item)),
            None => waiting.push(id),
        }
    }
    (done, waiting)
}

fn try_one(own: &OwnMir<'_>, mut finished: &Finished, id: ItemId) -> Option<Box<Item>> {
    let mut item = Item::from_packed(id, own.any_declaration(id)?.item().clone());
    item.lay_out(&mut finished).ok()?;
    Some(Box::new(item))
}
