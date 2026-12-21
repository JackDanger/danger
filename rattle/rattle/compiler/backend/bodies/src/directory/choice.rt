// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the items that some lead to, and asks for the directories' pages as it needs them.

use super::{Directory, Piece};
use base::ItemId;
use encoding::catalog::{Catalog, Entry, Run};
use encoding::paged::{Finder, Lookup};
use limits::RECENT_SYMBOLS;
use std::mem::replace;

#[derive(Drop)]
pub struct Choice<'a> {
    all: Vec<&'a Directory>,
    catalog: Catalog<'a>,
    pending: Vec<ItemId>,
    /// Some of the ids that it has looked up, since nearby items name the same few.
    recent: Vec<Option<ItemId>>,
    unread: Vec<Entry>,
    chosen: Vec<Piece>,
}

impl<'a> Choice<'a> {
    /// It is `None` if an id comes twice, which reading them all reports.
    pub(crate) fn new(all: &[&'a Directory], pending: Vec<ItemId>) -> Option<Self> {
        let finders: Vec<&'a Finder> = all.iter().map(|it| &it.finder).collect();
        let catalog = Catalog::new(&finders);
        catalog.repeated().is_empty().then_some(Choice {
            all: all.to_vec(),
            catalog,
            pending,
            recent: vec![None; RECENT_SYMBOLS],
            unread: Vec::new(),
            chosen: Vec::new(),
        })
    }

    /// Goes as far as it can, and gives what to add to the catalog. With nothing, it is done.
    pub fn advance(&mut self) -> Option<Vec<Run>> {
        for entry in replace(&mut self.unread, Vec::new()) {
            self.follow(entry)?;
        }
        while let Some(id) = self.pending.pop() {
            let slot = self.recent.get_mut(id.to_bits() as usize % RECENT_SYMBOLS)?;
            if slot.replace(id) != Some(id)
                && let Some(entry) = self.catalog.take_first(id.to_bits())
            {
                self.follow(entry)?;
            }
        }
        Some(self.catalog.runs(self.unread.clone()))
    }

    pub fn catalog(&mut self) -> &mut Catalog<'a> {
        &mut self.catalog
    }

    /// In the order of the directories and their files.
    pub fn finish(self) -> Vec<Piece> {
        let Choice { mut chosen, .. } = self;
        chosen.sort_unstable_by_key(|it| (it.owner, it.start));
        chosen
    }

    fn follow(&mut self, entry: Entry) -> Option<()> {
        match self.catalog.record(entry) {
            Lookup::Found([checksum, place, targets @ ..]) => {
                let (checksum, place) = (u64::from_le_bytes(*checksum), u64::from_le_bytes(*place));
                let piece = self.all.get(entry.0)?.piece(entry.0, checksum, place);
                self.chosen.push(piece?);
                for target in targets {
                    let id = u64::from_le_bytes(*target);
                    self.pending.push(ItemId::from_bits(id));
                }
            }
            Lookup::Unread(_) => self.unread.push(entry),
            _ => return None,
        }
        Some(())
    }
}
