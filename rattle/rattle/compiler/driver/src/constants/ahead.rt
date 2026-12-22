// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Guesses the numbers that later rounds would find one at a time, since each needs another.
//!
//! It writes each number into the headers of a round that is over. The next round computes them all
//! again. If a guess was wrong, the rounds start over and guess nothing.

use super::{Round, numbers};
use crate::scope::Scope;
use base::ItemId;
use std::collections::{HashMap, HashSet};
use types::{Head, IntTy, Item, ItemKind, Items, Scalar, Ty, Written};

#[derive(Drop)]
pub(super) struct StandIns {
    of_item: HashMap<ItemId, Vec<Head>>,
    holders: HashMap<Head, Vec<ItemId>>,
}

impl StandIns {
    /// Gives `None` if an impl or a trait has one, since the numbers may then depend on the rounds.
    pub(super) fn find(items: &Items) -> Option<Self> {
        let mut found = StandIns {
            of_item: HashMap::new(),
            holders: HashMap::new(),
        };
        for item in items.added() {
            let heads = stand_ins_in(item);
            if heads.is_empty() {
                continue;
            }
            if matches!(item.kind(), ItemKind::Impl(_) | ItemKind::Trait(_)) {
                return None;
            }
            for &head in &heads {
                found.holders.entry(head).or_default().push(item.id());
            }
            found.of_item.insert(item.id(), heads);
        }
        Some(found)
    }

    fn replace(&mut self, scope: &mut Scope, stand_in: Head, number: u64) {
        for id in self.holders.remove(&stand_in).unwrap_or_default() {
            let found = scope.definitions.items().find(id);
            if let Some(item) = found.and_then(|it| it.with_number(stand_in, number)) {
                scope.definitions.items_mut().insert(item);
            }
        }
    }
}

pub(super) fn stand_ins_in(item: &Item) -> Vec<Head> {
    let (table, mut heads) = (item.table(), Vec::new());
    for index in 0..table.len() {
        let head = table.head_at(Ty::from_index(index));
        if matches!(head, Head::Uncomputed(..)) {
            heads.push(head);
        }
    }
    heads
}

impl Round<'_> {
    /// Tries each number after those in the headers that it reads.
    pub(super) fn guess(
        &mut self,
        scope: &mut Scope,
        stand_ins: &mut StandIns,
        wanted: &[Head],
        computed: &mut HashMap<Head, u64>,
    ) {
        let mut stack = Vec::new();
        for &stand_in in wanted.iter().rev() {
            match computed.get(&stand_in) {
                Some(&number) => stand_ins.replace(scope, stand_in, number),
                None => stack.push((stand_in, false)),
            }
        }

        let mut started = HashSet::new();
        while let Some((stand_in, has_started)) = stack.pop() {
            if !started.insert(stand_in) && !has_started {
                continue;
            }
            self.scratch.evaluation_reads.clear();
            match self.try_again(scope, stand_in) {
                Some(number) if stand_ins.holders.contains_key(&stand_in) => {
                    computed.insert(stand_in, number);
                    stand_ins.replace(scope, stand_in, number);
                }
                Some(_) => {}
                None => {
                    let needed = self.needed(stand_ins, &started);
                    if !needed.is_empty() {
                        stack.push((stand_in, true));
                        stack.extend(needed.iter().map(|it| (*it, false)));
                    }
                }
            }
        }
    }

    fn try_again(&mut self, scope: &mut Scope, stand_in: Head) -> Option<u64> {
        if let Head::Uncomputed(_, Written::Elsewhere, _, id) = stand_in
            && self.failed.contains(&id)
        {
            self.visit(scope, id, true, &mut Vec::new()).ok()?;
            self.failed.remove(&id);
        }
        let (_, outcome) = numbers(scope, &mut self.scratch, &[stand_in]).pop()?;
        outcome.ok()
    }

    /// What the last try read and is yet to be tried. A constant goes by its value's stand-in.
    fn needed(&self, stand_ins: &StandIns, started: &HashSet<Head>) -> Vec<Head> {
        let mut needed = Vec::new();
        for id in &self.scratch.evaluation_reads {
            if self.failed.contains(id) {
                let ty = Scalar::Int(IntTy::Usize);
                needed.push(Head::Uncomputed(ty, Written::Elsewhere, 0, *id));
            }
            if let Some(heads) = stand_ins.of_item.get(id) {
                needed.extend(
                    heads
                        .iter()
                        .filter(|it| stand_ins.holders.contains_key(*it)),
                );
            }
        }
        needed.retain(|it| !started.contains(it));
        needed
    }
}
