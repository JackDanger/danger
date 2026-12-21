// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which outlines to try next, so that a chain of them doesn't retry every link in each round.

ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::error::Outcome;
use base::ItemId;
use std::collections::HashMap;
use types::Item;

/// It only orders the work. An outline that it misses is tried once it has none left.
#[derive(Drop)]
pub(super) struct Waiting {
    /// The positions of the outlines whose last turn lacked an item, by its short hash.
    by_item: HashMap<u16, Vec<usize>>,
    /// Those whose item has come since.
    woken: Vec<usize>,
}

impl Waiting {
    pub(super) fn new() -> Self {
        Waiting {
            by_item: HashMap::new(),
            woken: Vec::new(),
        }
    }

    pub(super) fn clear(&mut self) {
        self.by_item.clear();
        self.woken.clear();
    }

    pub(super) fn note(&mut self, turns: &Vec<(usize, Outcome<Item>)>) {
        for turn in turns {
            if let Some(id) = awaited(&turn.1) {
                let mut positions = self.take(id);
                positions.push(turn.0);
                self.by_item.insert(id, positions);
            }
        }
        for turn in turns {
            if let Ok(item) = &turn.1 {
                let mut positions = self.take(short_hash(item.id()));
                self.woken.append(&mut positions);
            }
        }
    }

    pub(super) fn take_woken(&mut self, count: usize) -> Vec<usize>
        ensures { All (λ it. it < count) result }
    {
        self.woken.sort_unstable();
        self.woken.reverse();

        let mut positions = Vec::new();
        while let Some(position) = self.woken.pop() {
            if position < count {
                positions.push(position);
            }
        }
        positions
    }

    fn take(&mut self, id: u16) -> Vec<usize> {
        self.by_item.remove(&id).unwrap_or(Vec::new())
    }
}

pub(crate) fn short_hash(id: ItemId) -> u16 {
    (id.to_bits() % 0xfff1) as u16
}

fn awaited(outline: &Outcome<Item>) -> Option<u16> {
    match outline {
        Err((_, Error::Awaits(id))) => Some(*id),
        _ => None,
    }
}
