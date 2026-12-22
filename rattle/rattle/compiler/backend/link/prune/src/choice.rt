// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A search that stops where it needs more of a stored object's listing.

use crate::copies::{self, Waiting};
use crate::index::{Expected, Index, Left};
use crate::{Kept, choose_all, with_blocks};
use base::ItemId;
use encoding::catalog::{Catalog, Run};
use limits::{ITEMS_PER_PRUNING_SEARCH, STARTS_PER_PRUNING_SEARCH};
use object::Linkable;
use pool::Pool;
use std::mem::replace;

/// Like [`crate::prune`], for objects of which some haven't been loaded.
#[derive(Drop)]
pub struct Choice<'a> {
    objects: &'a [Linkable<'a>],
    index: Index<'a>,
    left: Left,
    waiting: Vec<Waiting>,
    has_compared: bool,
}

impl<'a> Choice<'a> {
    pub fn new(objects: &'a [Linkable<'a>], roots: Vec<ItemId>, pool: &Pool) -> Self {
        let (index, mut left) = (Index::new(objects, pool), Left::new());
        left.pending = roots;
        index.add_roots(&mut left.pending);
        add_loose(objects, &mut left);
        Choice {
            objects,
            waiting: copies::all(&index, objects, pool),
            index,
            left,
            has_compared: false,
        }
    }

    pub(crate) fn index(&self) -> &Index<'a> {
        &self.index
    }

    /// Goes as far as it can, and gives what to add to the catalog. With nothing, it is done. The error
    /// is the position of a damaged object among the stored ones.
    pub fn advance(&mut self, pool: &Pool) -> Result<Vec<Run>, usize> {
        self.mark(pool);
        match self.left.damaged {
            Some(number) => Err(number),
            None => Ok(self.index.stored.runs(self.left.unread.clone())),
        }
    }

    /// Which thread reaches an item varies, but which items are reached doesn't.
    pub(crate) fn mark(&mut self, pool: &Pool) {
        for record in replace(&mut self.left.unread, Vec::new()) {
            self.left.follow(record, &self.index.stored);
        }
        self.spread(pool);
        if self.left.unread.is_empty() && !self.has_compared {
            self.has_compared = true;
            let index = &self.index;
            for mut ids in pool.map(self.objects, |object| stale(index, object)) {
                self.left.pending.append(&mut ids);
            }
            self.spread(pool);
        }
    }

    fn spread(&mut self, pool: &Pool) {
        while !self.left.pending.is_empty() {
            let starts = replace(&mut self.left.pending, Vec::new());
            for left in search(&self.index, &starts, pool) {
                self.left.append(left);
            }
            let waiting = replace(&mut self.waiting, Vec::new());
            self.waiting = copies::add_ready(&self.index, waiting, &mut self.left.pending);
        }
    }

    pub fn catalog(&mut self) -> &mut Catalog<'a> {
        &mut self.index.stored
    }

    pub fn finish(mut self, pool: &Pool) -> Vec<Kept> {
        let mut blocks = replace(&mut self.left.blocks, Vec::new());
        blocks.sort_unstable_by_key(|(number, place)| (*number, place.start(), place.end()));
        let kept = with_blocks(
            choose_all(&self.index, self.objects, pool),
            self.objects,
            blocks,
        );
        parallel::leave(pool, vec![self]);
        kept
    }
}

/// Whatever belongs to no item stays.
fn add_loose(objects: &[Linkable<'_>], left: &mut Left) {
    let mut file = 0usize;
    for object in objects {
        if let Linkable::Stored(stored) = object {
            left.unread
                .extend(stored.loose().iter().map(|place| (file, *place)));
            file = file.saturating_add(1);
        }
    }
}

fn search(index: &Index<'_>, starts: &[ItemId], pool: &Pool) -> Vec<Left> {
    if pool.threads() == 1 {
        return vec![index.search(starts, usize::MAX)];
    }
    let pieces = parallel::tasks(pool, starts, STARTS_PER_PRUNING_SEARCH);
    pool.map(&pieces, |piece| {
        index.search(*piece, ITEMS_PER_PRUNING_SEARCH)
    })
}

fn stale(index: &Index<'_>, object: &Linkable<'_>) -> Vec<ItemId> {
    let imports: Vec<Expected<'_>> = match object {
        Linkable::Loaded(it) => it.imports().iter().map(|it| Expected::Loaded(it)).collect(),
        Linkable::Stored(it) => it.imports().iter().map(|it| Expected::Stored(it)).collect(),
    };
    index.stale(&imports)
}
