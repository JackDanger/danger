// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For each key, the first row that has it in each of some files.

ghost { use Rattle.encoding.specs.Catalog as spec };
ghost { from RattleLemmas.Options use IfSome };

use crate::paged::Finder;
use base::{FixedIndex, ItemId};

#[derive(Drop)]
pub(super) struct Table {
    index: FixedIndex,
    /// For each key in the index.
    firsts: Vec<Link>,
    later: Vec<Link>,
    ghost is_linked: {
        (length index.ids ≡ length firsts) × spec.AreLinked firsts later
    },
}

/// A file's position and its row, and one more than the position in `later` of another, or zero.
#[derive(Clone, Copy)]
pub(super) struct Link {
    pub first: (usize, usize),
    pub next: usize,
}

impl Table {
    pub fn with_room(count: usize) -> Self
        ensures { (files : List spec.File) → spec.HaveKeys files result }
    {
        Table {
            index: FixedIndex::with_room(count),
            firsts: Vec::with_capacity(count),
            later: Vec::new(),
        }
    }

    pub fn add_file(&mut self, number: usize, finder: &Finder)
        ensures keeps { spec.StillHas self.old self.new }
        ensures adds { spec.HasFirsts self.new number finder.now.keys.keys (length finder.now.keys.keys) }
        ensures keyed {
            (files : List spec.File)
            → spec.IsFinderAt files number finder
            → spec.HaveKeys files self.old
            → spec.HaveKeys files self.new
        }
    {
        let mut last = None;
        for row in 0..finder.len() {
            let key = finder.key(row);
            if last != Some(key) {
                self.insert(key, (number, row));
            }
            last = Some(key);
        }
    }

    fn insert(&mut self, key: u64, first: (usize, usize))
        ensures keeps { spec.StillHas self.old self.new }
        ensures adds { spec.Has self.new key first }
        ensures keyed {
            (files : List spec.File)
            → spec.Leads files key first first.1
            → spec.HaveKeys files self.old
            → spec.HaveKeys files self.new
        }
    {
        let Table {
            index,
            firsts,
            later,
        } = self;
        if index.add(ItemId::from_bits(key)) == Some(true) {
            firsts.push(Link { first, next: 0 });
        } else if let Some(at) = index.get(ItemId::from_bits(key)) {
            let head = firsts[at];
            later.push(Link {
                first,
                next: head.next,
            });
            firsts[at] = Link {
                first: head.first,
                next: later.len(),
            };
        } else {
            base::table_is_full();
        }
    }

    #[inline]
    pub fn find(&self, key: u64) -> Option<Link>
        ensures value { result ≡ spec.head_of self.now key }
        ensures linked { IfSome result λ it. it.next ≤ length self.now.later }
        ensures keyed {
            (files : List spec.File)
            → spec.HaveKeys files self.now
            → IfSome result λ it. spec.Leads files key it.first it.first.1
        }
    {
        Some(self.firsts[self.index.get(ItemId::from_bits(key))?])
    }

    pub fn firsts(&self) -> &[Link]
        ensures { result.now ≡ self.now.firsts }
    {
        &self.firsts
    }

    #[inline]
    pub fn later(&self) -> &[Link]
        ensures value { result.now ≡ self.now.later }
        ensures linked { spec.GoBack result.now }
    {
        &self.later
    }
}
