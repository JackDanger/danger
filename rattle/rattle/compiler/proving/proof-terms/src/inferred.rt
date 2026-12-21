// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure's contract, where it is read off the body.
//!
//! Its `pre` has a field for each goal, and its `post` has a case for each return, with what is known there.

mod callers;
mod kept;
mod reading;
mod restating;

use base::ItemId;
pub(crate) use reading::Reading;
use std::cell::Cell;
use std::collections::BTreeMap;

/// What a caller's proof has to know of one.
#[derive(Clone, Drop)]
pub struct Contract {
    /// The fields of its `pre`. With none, that is `⊤`.
    goals: Vec<String>,
    /// For the caller's author.
    text: String,
}

impl Contract {
    pub fn new() -> Self {
        Contract {
            goals: Vec::new(),
            text: String::new(),
        }
    }
}

/// Those of a crate, by method. Each has a number, in the order that they were read.
#[derive(Drop)]
pub struct Contracts(BTreeMap<ItemId, (usize, Contract)>);

impl Contracts {
    pub fn new() -> Self {
        Contracts(BTreeMap::new())
    }

    pub fn insert(&mut self, method: ItemId, contract: Contract) {
        let number = self.0.len();
        self.0.insert(method, (number, contract));
    }

    /// A closure sees only those that were read before it, so that its proof has the goals that were read.
    fn seen_by(&self, caller: ItemId, method: ItemId) -> Option<&Contract> {
        let (number, contract) = self.0.get(&method)?;
        match self.0.get(&caller) {
            Some(own) if own.0 <= *number => None,
            _ => Some(contract),
        }
    }
}

/// For reading one item's closures without those of the items before it. What is read that way is what
/// would be read after them, unless one of theirs is asked for.
#[derive(Clone, Copy)]
pub struct Unread<'a> {
    /// The position of the first item that has each method.
    pub owners: &'a BTreeMap<ItemId, usize>,
    /// The items before this position are the unread ones, but for the next field's.
    pub end: usize,
    /// This one's are read.
    pub own: Option<usize>,
    pub is_asked: &'a Cell<bool>,
}

impl Unread<'_> {
    fn note_use(self, method: ItemId) {
        if matches!(self.owners.get(&method), Some(owner) if *owner < self.end && Some(*owner) != self.own)
        {
            self.is_asked.set(true);
        }
    }
}
