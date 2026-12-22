// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computes constants on the pool, a layer at a time.
//!
//! The scope stays as it is during a layer, so its constants share what has been tested and loaded.
//! One that leads to a waiting constant stops there, and goes in a later layer than that one. Those
//! that fail, stop too often or wait for each other are still waiting at the end.

use super::worker::{Settled, Worker};
use super::{Round, add_owners, settle};
use crate::passes::Claim;
use crate::scope::Scope;
use crate::scratch::{LatestMarks, Scratch, Scratches, SpareTested};
use base::ItemId;
use limits::{MAX_CONSTANT_TRIES, TASKS_PER_CONSTANT_LAYER};
use pool::Pool;
use std::collections::{HashMap, HashSet};
use types::Tested;

#[derive(Drop)]
struct Layers {
    next: Vec<ItemId>,
    /// Of each constant that has been started.
    tries: HashMap<ItemId, usize>,
    /// By the constant that each waits for now.
    waiters: HashMap<ItemId, Vec<Waiter>>,
}

/// A constant, and those that it has yet to wait for.
#[derive(Drop)]
struct Waiter {
    id: ItemId,
    needed: Vec<ItemId>,
}

/// What one task made of its constants.
#[derive(Drop)]
struct Tried {
    settled: Vec<(ItemId, Settled)>,
    waiters: Vec<Waiter>,
    reads: Vec<ItemId>,
    claims: Vec<Claim>,
    owners: HashMap<ItemId, ItemId>,
}

impl Round<'_> {
    /// Visits the roots, and the constants that they lead to.
    pub(super) fn visit_layers(&mut self, scope: &mut Scope, roots: &[ItemId], runs: bool) {
        let mut layers = Layers {
            next: Vec::new(),
            tries: HashMap::new(),
            waiters: HashMap::new(),
        };
        layers.start(roots);

        self.swap_waiting(scope);
        while !layers.next.is_empty() {
            let tasks = deal(&layers.next);
            layers.next.clear();
            for tried in try_tasks(scope, self.scratches, self.pool, &tasks, runs) {
                self.keep(scope, &mut layers, tried);
            }
        }
        self.swap_waiting(scope);
    }

    fn keep(&mut self, scope: &mut Scope, layers: &mut Layers, tried: Tried) {
        let Tried {
            settled,
            waiters,
            reads,
            claims,
            owners,
        } = tried;
        self.scratch.evaluation_reads.extend_from_slice(&reads);
        self.scratch.claims.extend_from_slice(&claims);
        add_owners(scope, &owners);

        for (id, mut it) in settled {
            if it.value.is_some() {
                scope.computing.final_values.insert(id);
            }
            if let Some(kept) = it.kept.take() {
                scope.computing.kept.insert(id, kept);
            }
            settle(scope, id, it);
            scope.computing.waiting.remove(&id);
            layers.wake(&scope.computing.waiting, id);
        }
        for waiter in waiters {
            layers.start(&waiter.needed);
            layers.wait(&scope.computing.waiting, waiter);
        }
    }
}

impl Layers {
    fn start(&mut self, constants: &[ItemId]) {
        for &id in constants {
            if !self.tries.contains_key(&id) {
                self.add(id);
            }
        }
    }

    fn add(&mut self, id: ItemId) {
        let tries = self.tries.get(&id).copied().unwrap_or(0);
        if tries < MAX_CONSTANT_TRIES {
            self.tries.insert(id, tries + 1);
            self.next.push(id);
        }
    }

    fn wait(&mut self, waiting: &HashSet<ItemId>, mut waiter: Waiter) {
        while let Some(other) = waiter.needed.pop() {
            if waiting.contains(&other) {
                self.waiters.entry(other).or_default().push(waiter);
                return;
            }
        }
        self.add(waiter.id);
    }

    fn wake(&mut self, waiting: &HashSet<ItemId>, settled: ItemId) {
        for waiter in self.waiters.remove(&settled).unwrap_or_default() {
            self.wait(waiting, waiter);
        }
    }
}

/// Neighbors go to different tasks, since slow constants tend to be written together.
fn deal(layer: &[ItemId]) -> Vec<Vec<ItemId>> {
    let mut tasks: Vec<Vec<ItemId>> = Vec::new();
    for (index, &id) in layer.iter().enumerate() {
        match tasks.get_mut(index % TASKS_PER_CONSTANT_LAYER) {
            Some(task) => task.push(id),
            None => tasks.push(vec![id]),
        }
    }
    tasks
}

fn try_tasks(
    scope: &Scope,
    scratches: &Scratches,
    pool: &Pool,
    tasks: &[Vec<ItemId>],
    runs: bool,
) -> Vec<Tried> {
    // The items change after each layer.
    let none = LatestMarks::new();
    let spare = &SpareTested::new(scope.definitions.items(), &none);
    pool.map(tasks, |task| try_task(scope, scratches, spare, task, runs))
}

fn try_task(
    scope: &Scope,
    scratches: &Scratches,
    spare: &SpareTested<'_>,
    constants: &[ItemId],
    runs: bool,
) -> Tried {
    let (mut scratch, mut tested) = (scratches.take(), spare.take());
    let (settled, waiters) = try_each(scope, &mut scratch, &mut tested, constants, runs);
    let tried = Tried {
        settled,
        waiters,
        reads: scratch.evaluation_reads.clone(),
        claims: scratch.claims.clone(),
        owners: scratch.take_owners(),
    };
    scratch.awaited.clear();
    scratches.give_back(scratch);
    spare.give_back(tested);
    tried
}

fn try_each(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    constants: &[ItemId],
    runs: bool,
) -> (Vec<(ItemId, Settled)>, Vec<Waiter>) {
    let mut worker = Worker::new(scope, scratch, tested);
    let (mut settled, mut waiters) = (Vec::new(), Vec::new());
    for &id in constants {
        let first_read = worker.scratch.evaluation_reads.len();
        let typed = worker.check(id);
        if let Ok(mut it) = worker.finish(id, typed, runs) {
            if it.kept.is_some() && !scope.computing.has_room_for(id) {
                it.kept = None;
            }
            settled.push((id, it));
            continue;
        }

        let mut needed = worker
            .scratch
            .reads_among(first_read, &scope.computing.waiting);
        needed.retain(|read| *read != id);
        if !needed.is_empty() {
            waiters.push(Waiter { id, needed });
        }
    }
    (settled, waiters)
}
