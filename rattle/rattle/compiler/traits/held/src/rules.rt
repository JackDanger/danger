// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each hidden type's verdict on each marker.
//!
//! Futures can hold each other, so each starts with the best verdict, which is lowered until none changes.

ghost { from Rattle.held.specs.Verdicts use arguments_needed };

use crate::conditions::Conditions;
use crate::holdings::Holdings;
use crate::search::Search;
use crate::types_in::all_in;
use crate::verdicts::{Key, Verdicts};
use base::ItemId;
use std::collections::{BinaryHeap, HashMap};
use std::mem::replace;
use std::sync::Arc;
use traits::{Impls, Trust};
use types::proved::Inference;
use types::{Item, Items, Table, Ty};
use walk::{Postorder, Step};

/// Where nothing reads the conditions, any number of arguments will do.
const ANY_COUNT: usize = usize::MAX;

#[derive(Drop)]
pub struct Crate<'a> {
    pub(crate) items: &'a Items,
    pub(crate) impls: &'a Impls,
    /// For each hidden type, its body's holdings and what it holds.
    holders: HashMap<ItemId, (&'a Holdings, &'a [Ty])>,
    order: Vec<ItemId>,
}

impl<'a> Crate<'a> {
    pub fn new(items: &'a Items, impls: &'a Impls) -> Self {
        Crate {
            items,
            impls,
            holders: HashMap::new(),
            order: Vec::new(),
        }
    }

    /// In the order that they were added.
    pub fn hidden_types(&self) -> Vec<ItemId> {
        self.order.clone()
    }

    pub fn add(&mut self, holdings: &'a Holdings) {
        for holder in &holdings.holders {
            if let Some(id) = holder.id {
                self.holders.insert(id, (holdings, holder.types.as_slice()));
                self.order.push(id);
            }
        }
    }
}

#[derive(Drop)]
pub enum Verdict {
    Holds(Conditions),
    Lacks(Arc<Lack>),
    /// It depends on a body that has an error.
    Unchecked,
    /// It reached a limit.
    Undecided,
}

/// A type of this item's body, and a trait that it wasn't shown to have.
#[derive(Drop)]
pub struct Lack {
    pub item: ItemId,
    pub table: Table,
    pub ty: Ty,
    pub needed: ItemId,
    pub reason: Reason,
}

#[derive(Clone, Copy)]
pub enum Reason {
    Unimplemented,
    /// It may have the trait at only some lifetimes.
    Lifetimes,
}

impl Lack {
    pub fn copy_into(&self, inference: &mut Inference) -> Option<Ty> {
        let mut walk = Postorder::new(self.ty);
        loop {
            match walk.step() {
                Step::Enter(part) | Step::Leave(part) if !self.table.has(part) => return None,
                Step::Enter(part) => walk.open(part, self.table.children_at(part)),
                Step::Leave(part) => {
                    let children = all_in(inference.table(), walk.results())?;
                    let copy = inference.make(
                        self.table.head_at(part),
                        self.table.lifetimes_at(part),
                        &children,
                    );
                    walk.finish(copy);
                }
                Step::Done => return Some(walk.result()),
            }
        }
    }
}

/// It works out only those that are asked for. Each call has to give the same crate.
#[derive(Drop)]
pub struct Rules {
    verdicts: Verdicts,
}

/// The verdicts that may still change, numbered as they were met.
#[derive(Drop)]
struct Unsettled {
    entries: HashMap<Key, Entry>,
    keys: Vec<Key>,
    /// The last to be met goes first, so a caller mostly waits for its callees.
    queue: BinaryHeap<u64>,
}

#[derive(Drop)]
struct Entry {
    number: u64,
    is_queued: bool,
    readers: Vec<Key>,
}

impl Unsettled {
    fn add(&mut self, key: Key) {
        let number = self.keys.len() as u64;
        self.entries.insert(
            key,
            Entry {
                number,
                is_queued: true,
                readers: Vec::new(),
            },
        );
        self.keys.push(key);
        self.queue.push(number);
    }

    fn push(&mut self, key: Key) {
        if let Some(entry) = self.entries.get_mut(&key)
            && !replace(&mut entry.is_queued, true)
        {
            self.queue.push(entry.number);
        }
    }

    fn pop(&mut self) -> Option<Key> {
        let key = *self.keys.get(self.queue.pop()? as usize)?;
        self.entries.get_mut(&key)?.is_queued = false;
        Some(key)
    }

    fn wake_readers(&mut self, key: Key) {
        let Some(entry) = self.entries.get_mut(&key) else {
            return;
        };
        for &reader in &replace(&mut entry.readers, Vec::new()) {
            self.push(reader);
        }
    }
}

impl Rules {
    pub fn new() -> Self {
        Rules {
            verdicts: Verdicts::new(),
        }
    }

    pub fn verdict(
        &mut self,
        krate: &Crate<'_>,
        hidden: &Item,
        marker: ItemId,
    ) -> Option<&Verdict> {
        let key = (hidden.id(), marker, hidden.generics().parameters().len());
        self.settle(krate, &[key]);
        self.verdicts.get(key)
    }

    /// Gives `None` if the type has the marker at all of its function's arguments.
    pub fn refute_promise(
        &mut self,
        krate: &Crate<'_>,
        hidden: ItemId,
        marker: ItemId,
    ) -> Option<Verdict> {
        match krate.holders.get(&hidden) {
            Some(&(holdings, types)) => self.refute(krate, holdings, types, marker),
            None => Some(Verdict::Unchecked),
        }
    }

    /// The first of a body's assumptions that is wrong, by its position.
    pub fn refute_assumed(
        &mut self,
        krate: &Crate<'_>,
        holdings: &Holdings,
    ) -> Option<(usize, Verdict)> {
        loop {
            let (refuted, read) = self.try_assumed(krate, holdings);
            if refuted.is_some() || !self.settle(krate, &read) {
                return refuted;
            }
        }
    }

    fn try_assumed<'a>(
        &'a self,
        krate: &Crate<'a>,
        holdings: &'a Holdings,
    ) -> (Option<(usize, Verdict)>, Vec<Key>) {
        let Some(mut search) = Search::new(
            krate,
            holdings,
            &self.verdicts,
            Trust::Hidden,
            ANY_COUNT,
        ) else {
            return (Some((0, Verdict::Undecided)), Vec::new());
        };
        for (position, &(ty, marker)) in holdings.assumed.iter().enumerate() {
            let verdict = search.decide(&[ty], marker);
            if !matches!(verdict, Verdict::Holds(_)) {
                return (Some((position, verdict)), Vec::new());
            }
        }
        (None, replace(&mut search.read, Vec::new()))
    }

    fn refute(
        &mut self,
        krate: &Crate<'_>,
        holdings: &Holdings,
        types: &[Ty],
        marker: ItemId,
    ) -> Option<Verdict> {
        loop {
            let (verdict, read) = self.search(
                krate,
                holdings,
                types,
                marker,
                Trust::Hidden,
                ANY_COUNT,
            );
            if !matches!(verdict, Verdict::Holds(_)) {
                return Some(verdict);
            }
            if !self.settle(krate, &read) {
                return None;
            }
        }
    }

    fn search<'a>(
        &'a self,
        krate: &Crate<'a>,
        holdings: &'a Holdings,
        types: &[Ty],
        marker: ItemId,
        trust: Trust,
        arguments: usize,
    ) -> (Verdict, Vec<Key>)
        ensures { arguments_needed result.0 ≤ arguments }
    {
        let Some(mut search) = Search::new(krate, holdings, &self.verdicts, trust, arguments) else {
            return (Verdict::Undecided, Vec::new());
        };
        let verdict = search.decide(types, marker);
        (verdict, replace(&mut search.read, Vec::new()))
    }

    /// Says whether any of these was new.
    fn settle(&mut self, krate: &Crate<'_>, keys: &[Key]) -> bool {
        let mut unsettled = Unsettled {
            entries: HashMap::new(),
            keys: Vec::new(),
            queue: BinaryHeap::new(),
        };
        for &key in keys {
            self.start(key, &mut unsettled);
        }
        while let Some(key) = unsettled.pop() {
            self.lower(krate, key, &mut unsettled);
        }
        !unsettled.keys.is_empty()
    }

    fn start(&mut self, key: Key, unsettled: &mut Unsettled) {
        if self.verdicts.get(key).is_none() {
            self.verdicts
                .insert(key, Verdict::Holds(Conditions::none()));
            unsettled.add(key);
        }
    }

    fn lower(&mut self, krate: &Crate<'_>, key: Key, unsettled: &mut Unsettled) {
        let Some(Verdict::Holds(old)) = self.verdicts.get(key) else {
            return;
        };
        let count = old.all.len();
        let (verdict, read) = match krate.holders.get(&key.0) {
            Some(&(holdings, types)) => {
                self.search(krate, holdings, types, key.1, Trust::Parameters, key.2)
            }
            None => (Verdict::Unchecked, Vec::new()),
        };
        for &other in &read {
            self.start(other, unsettled);
            if let Some(entry) = unsettled.entries.get_mut(&other) {
                entry.readers.push(key);
            }
        }

        // Conditions are only ever added.
        if !matches!(&verdict, Verdict::Holds(new) if new.all.len() <= count) {
            self.verdicts.insert(key, verdict);
            unsettled.wake_readers(key);
        }
    }
}
