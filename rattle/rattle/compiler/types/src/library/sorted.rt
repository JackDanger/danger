// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A list of ids, and a way to find one.

ghost { use Rattle.types.specs.Internal.Stored as spec };
ghost { from native.List use get_elem? as slice_get };

use base::{ItemId, Snapshot};
use encoding::{Keys, Words, keys};
use memo::{Memo, Suits};

const IDS_IN_A_BUCKET: usize = 2;

#[derive(Drop)]
pub struct Sorted {
    keys: Keys,
    /// The same, for those who need a slice.
    copy: Memo<Snapshot<Keys>, Copied>,
    ghost is_of_keys: { copy.value ≡ keys },
}

#[derive(Drop)]
struct Copied {
    ids: Vec<ItemId>,
}

impl Suits<Snapshot<Keys>> for Copied {
    ghost suits = { λ keys it. it.ids ≡ keys.value.keys };
}

impl Sorted {
    /// They should rise.
    pub(super) fn columns(ids: &[ItemId]) -> keys::Columns {
        let words: Vec<u64> = ids.iter().map(|it| it.to_bits()).collect();
        Keys::columns(&words, IDS_IN_A_BUCKET)
    }

    pub(super) fn new(columns: keys::Columns) -> Self {
        let keys = Keys::new(columns);
        let copy = Memo::new(&Snapshot::of(&keys));
        Sorted { keys, copy }
    }

    pub(super) fn keys(&self) -> Keys
        ensures { result ≡ self.now.keys }
    {
        self.keys.share()
    }

    pub(super) fn words(&self) -> Words {
        self.keys.words()
    }

    #[inline]
    pub(super) fn len(&self) -> usize
        ensures value { result ≡ length self.now.keys.keys }
        ensures small { result < 2 ^ 61 }
    {
        self.keys.len()
    }

    #[inline]
    pub(super) fn get(&self, position: usize) -> Option<ItemId>
        ensures { result ≡ slice_get self.now.keys.keys position }
    {
        if position < self.keys.len() {
            Some(ItemId::from_bits(self.keys.get(position)))
        } else {
            None
        }
    }

    /// The first call copies them.
    pub(super) fn ids(&self) -> &[ItemId]
        ensures { result.now ≡ self.now.keys.keys }
    {
        if let Some(copied) = self.copy.get() {
            return &copied.ids;
        }
        let ids = ids_in(&self.keys);
        &self.copy.fill(Copied { ids }).ids
    }

    /// The last with this id.
    #[inline]
    pub(super) fn position_of(&self, id: ItemId) -> Option<usize>
        ensures { result ≡ spec.position_of self.now id }
    {
        let (start, mut end) = self.keys.range(id.to_bits());
        while end > start {
            end -= 1;
            if self.is_at(id, end) {
                return Some(end);
            }
        }
        None
    }

    #[inline]
    fn is_at(&self, id: ItemId, position: usize) -> bool
        ensures { result ≡ spec.is_at self.now id position }
    {
        match self.get(position) {
            Some(it) => it.to_bits() == id.to_bits(),
            None => false,
        }
    }
}

fn ids_in(keys: &Keys) -> Vec<ItemId>
    ensures { result ≡ keys.now.keys }
{
    let mut ids = Vec::with_capacity(keys.len());
    for position in 0..keys.len() {
        ids.push(ItemId::from_bits(keys.get(position)));
    }
    ids
}
