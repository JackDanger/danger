// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds an item by its symbol. The table is in shards, which threads fill apart.

ghost { from Rattle.link.specs.Internal.Measure use IsMeasureOf, definitions_in };
ghost { from Rattle.link.specs.Internal.Shards use AreNumbers, IsCount, shard_of };

use super::Placed;
use crate::Error;
use crate::section::{Site, Sizes};
use limits::{CHEAP_STEPS_PER_TASK, MAX_SHARDS};
use object::{Declaration, Symbol};
use pool::Pool;
use std::collections::HashMap;

#[derive(Clone, Copy)]
pub struct Entry<'a> {
    pub(crate) declaration: &'a Declaration,
    /// How many items come before it.
    pub(crate) index: usize,
    pub(crate) site: Site,
}

/// Two items with one symbol, and the later one's index.
#[derive(Clone, Copy)]
struct Conflict<'a> {
    first: &'a Declaration,
    second: &'a Declaration,
    index: usize,
}

#[derive(Drop)]
struct Shard<'a> {
    entries: HashMap<u128, Entry<'a>>,
    /// The first among this shard's symbols, where it stopped.
    conflict: Option<Conflict<'a>>,
}

#[derive(Drop)]
pub struct Table<'a> {
    shards: Vec<Shard<'a>>,
    ghost has_shards: { IsCount (length shards) },
}

impl<'a> Table<'a> {
    ghost { from Rattle.link.specs.Internal.Table use AreFilled, IsFilled, Tabulates, find_in };

    #[partial]
    pub fn new(items: &[Placed<'a>], sizes: &Sizes, pool: &Pool) -> Result<Self, Error>
        requires { IsMeasureOf sizes.now items.now }
        ensures { Tabulates sizes.now (definitions_in items.now) result }
    {
        let count = shard_count(items.len(), pool.threads());
        let shards = pool.map(
            numbers(count).as_slice(),
            |shard: &usize| -> Shard<'a>
                requires count { IsCount count.now }
                requires measured { IsMeasureOf sizes.now items.now }
                ensures {
                    IsFilled sizes.now (definitions_in items.now) count.now shard.now result
                }
            { Shard::filled(*shard, count, items, sizes) },
        );
        Self::of_shards(shards)
    }

    pub fn alone(items: &[Placed<'a>], sizes: &Sizes) -> Result<Self, Error>
        requires { IsMeasureOf sizes.now items.now }
        ensures { Tabulates sizes.now (definitions_in items.now) result }
    {
        Self::of_shards(vec![Shard::filled(0, 1, items, sizes)])
    }

    fn of_shards(shards: Vec<Shard<'a>>) -> Result<Self, Error>
        requires { IsCount (length shards) }
        ensures {
            (sizes : _) (definitions : _)
            → AreFilled sizes definitions shards
            → Tabulates sizes definitions result
        }
    {
        match Shard::first_conflict(shards.as_slice()) {
            Some(conflict) => Err(conflict.error()),
            None => Ok(Table { shards }),
        }
    }

    #[inline(always)]
    pub fn find(&self, symbol: Symbol) -> Option<Entry<'a>>
        ensures { result ≡ find_in self.now symbol }
    {
        let key = symbol.key();
        let shard = &self.shards[shard_of(key, self.shards.len())];
        shard.entries.get(&key).copied()
    }
}

impl<'a> Shard<'a> {
    ghost { from Rattle.link.specs.Internal.Table use HasConflict, IsFilled };
    ghost { from RattleLemmas.Quantifiers use All, Any };
    ghost { from RattleLemmas.Options use MatchOption };

    fn filled(shard: usize, count: usize, items: &[Placed<'a>], sizes: &Sizes) -> Self
        requires count { IsCount count }
        requires measured { IsMeasureOf sizes.now items.now }
        ensures { IsFilled sizes.now (definitions_in items.now) count shard result }
    {
        let mut entries = HashMap::with_capacity(items.len() / count);
        for index in 0..items.len() {
            let item = items[index];
            let key = item.definition.symbol().key();
            if shard_of(key, count) != shard {
                continue;
            }

            let declaration = item.definition.declaration();
            let entry = Entry {
                declaration,
                index,
                site: sizes.site(item.definition.contents(), item.slot),
            };
            if let Some(earlier) = entries.insert(key, entry) {
                let conflict = Conflict {
                    first: earlier.declaration,
                    second: declaration,
                    index,
                };
                return Shard {
                    entries,
                    conflict: Some(conflict),
                };
            }
        }
        Shard {
            entries,
            conflict: None,
        }
    }

    fn first_conflict(shards: &[Self]) -> Option<Conflict<'a>>
        ensures {
            MatchOption result
              (All (λ it. it.conflict ≡ None) shards.now)
              λ _. Any HasConflict shards.now
        }
    {
        let mut first: Option<Conflict<'a>> = None;
        for shard in shards {
            if let Some(conflict) = shard.conflict {
                first = Some(conflict.or_earlier(first));
            }
        }
        first
    }
}

impl<'a> Conflict<'a> {
    fn or_earlier(self, other: Option<Self>) -> Self {
        match other {
            Some(other) if other.index < self.index => other,
            _ => self,
        }
    }

    fn error(self) -> Error {
        if self.first.name() == self.second.name() {
            Error::Duplicate(self.first.name().clone())
        } else {
            Error::Collision(self.first.name().clone(), self.second.name().clone())
        }
    }
}

fn shard_count(items: usize, threads: usize) -> usize
    ensures { IsCount result }
{
    (items / CHEAP_STEPS_PER_TASK)
        .min(threads)
        .min(MAX_SHARDS)
        .max(1)
}

/// Most of a key is a hash, so this scales a byte of it, which is faster than dividing.
#[inline(always)]
fn shard_of(key: u128, count: usize) -> usize
    requires { IsCount count }
    ensures value { result ≡ shard_of key count }
    ensures inside { result < count }
{
    (key & 0xfff) as usize / 16 * count / 256
}

fn numbers(count: usize) -> Vec<usize>
    ensures { AreNumbers count result }
{
    let mut all = Vec::with_capacity(count);
    for index in 0..count {
        all.push(index);
    }
    all
}
