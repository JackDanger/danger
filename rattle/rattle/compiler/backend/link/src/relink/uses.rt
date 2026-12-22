// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds what uses an item that has moved or gone.

use super::changes::Linked;
use super::image::Image;
use super::write;
use limits::SCANNED_BATCHES_PER_THREAD;
use object::{Batch, Definition, Symbol};
use pool::Pool;
use std::collections::HashSet;

const FILTER_WORDS: usize = 64;

/// A bit for the hash of each symbol that a batch uses, so that a search can skip most batches.
#[derive(Drop)]
pub struct Filter {
    words: [u64; FILTER_WORDS],
}

impl Filter {
    fn new() -> Self {
        Filter {
            words: [0; FILTER_WORDS],
        }
    }

    pub fn of(batch: &Batch) -> Self {
        let mut filter = Filter::new();
        for it in batch.definitions() {
            filter.add_targets(it);
        }
        filter
    }

    fn of_keys(keys: &HashSet<u128>) -> Self {
        let mut filter = Filter::new();
        for key in keys.iter() {
            filter.add(*key);
        }
        filter
    }

    #[inline(always)]
    fn add_targets(&mut self, user: &Definition) {
        'relocations: for it in user.contents().relocations() {
            self.add(it.target().key());
        }
        'pointers: for it in user.contents().pointers() {
            self.add(it.target().key());
        }
    }

    #[inline(always)]
    fn add(&mut self, key: u128) {
        let folded = ((key ^ key >> 64) % (1 << 64)) as u64;
        let hash = folded.wrapping_mul(0x9e37_79b9_7f4a_7c15) / (1 << 52);

        self.words[(hash / 64) as usize] |= 1u64.rotate_left((hash % 64) as u32);
    }

    fn meets(&self, other: &Filter) -> bool {
        let mut common = 0u64;
        for index in 0..FILTER_WORDS {
            common |= self.words[index] & other.words[index];
        }
        common != 0
    }
}

/// The symbols whose uses have to be looked at again. Only an object that defines or imports an item
/// may use it, unless it is the runtime's, which never move.
#[derive(Drop)]
pub struct Unsettled {
    symbols: HashSet<u128>,
    /// Those that define one of them or did, and those that imported one.
    objects: HashSet<usize>,
}

impl Unsettled {
    pub fn new(dropped_imports: &HashSet<u128>, with_new_imports: &[usize]) -> Self {
        Unsettled {
            symbols: dropped_imports.clone(),
            objects: with_new_imports.iter().copied().collect(),
        }
    }

    pub fn add(&mut self, symbol: Symbol, object: usize) {
        self.symbols.insert(symbol.key());
        self.objects.insert(object);
    }

    fn may_be_used_by(&self, position: usize, object: &Linked) -> bool {
        self.objects.contains(&position) || object.imports.has_any(&self.symbols)
    }
}

/// Writes every definition that uses one of these symbols again.
#[partial]
pub fn update(
    unsettled: &Unsettled,
    linked: &[Linked],
    image: &mut Image,
    pool: &Pool,
) -> Option<()> {
    let symbols = &unsettled.symbols;
    if symbols.is_empty() {
        return Some(());
    }

    let batches = candidates(unsettled, linked);
    let alone = pool.alone();
    let pool = if batches.len() < SCANNED_BATCHES_PER_THREAD {
        &alone
    } else {
        pool
    };
    let found = pool.map(&batches, |batch| users_in(*batch, symbols));
    write_users(found.as_slice(), linked, image)
}

fn candidates<'a>(unsettled: &Unsettled, linked: &'a [Linked]) -> Vec<&'a Batch> {
    let (wanted, mut batches) = (Filter::of_keys(&unsettled.symbols), Vec::new());
    'objects: for (position, object) in linked.iter().enumerate() {
        if !unsettled.may_be_used_by(position, object) {
            continue;
        }
        'batches: for it in &object.batches {
            if it.1.meets(&wanted) {
                batches.push(&it.0);
            }
        }
    }
    batches
}

fn users_in<'a>(batch: &'a Batch, symbols: &HashSet<u128>) -> Vec<&'a Definition> {
    let mut users = Vec::new();
    for it in batch.definitions() {
        if uses_any(it, symbols) {
            users.push(it);
        }
    }
    users
}

#[inline(always)]
fn uses_any(user: &Definition, symbols: &HashSet<u128>) -> bool {
    'relocations: for it in user.contents().relocations() {
        if is_among(it.target(), symbols) {
            return true;
        }
    }
    'pointers: for it in user.contents().pointers() {
        if is_among(it.target(), symbols) {
            return true;
        }
    }
    false
}

#[inline(always)]
fn is_among(symbol: Symbol, symbols: &HashSet<u128>) -> bool {
    symbols.contains(&symbol.key())
}

fn write_users(found: &[Vec<&Definition>], linked: &[Linked], image: &mut Image) -> Option<()> {
    for users in found {
        write::definitions(users.as_slice(), linked, image)?;
    }
    Some(())
}
