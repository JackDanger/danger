// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lays a library's lists out for its file.

ghost { from Rattle.encoding.specs.Keys use FindsAll, NeverFall, Rise };
ghost { use Rattle.types.specs.Internal.Relisted as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Sorting use IsPermutation };
ghost { from native.List use get_elem? as slice_get };

use super::{Pair, Stored};
use base::checked::to_u32;
use base::{ItemId, ItemIndex};
use encoding::{Keys, Numbers, Words};

const KEYS_IN_A_BUCKET: usize = 2;

const WHOLE: u128 = 1 << 64;

pub(super) fn stored(pairs: &[Pair], known: &[ItemId]) -> Stored
    ensures {
        NeverFall known.now → length pairs.now < 2 ^ 32 → spec.GivesBack result known.now pairs.now
    }
{
    let (keys, starts, ids) = in_columns(pairs);
    let (listed, others) = positions_of(&ids, known);
    (
        (
            Keys::columns(&keys, KEYS_IN_A_BUCKET),
            Numbers::columns(&starts),
        ),
        (Numbers::columns(&listed), Words::of(&others)),
    )
}

pub(super) fn keys_of(keys: &[u64]) -> Keys
    requires { Rise keys.now (length keys.now) × (length keys.now < 2 ^ 32) }
    ensures { (result.keys ≡ keys.now) × FindsAll result.keys result.starts }
{
    Keys::new(Keys::columns(keys, KEYS_IN_A_BUCKET))
}

/// The keys, where each one's list starts, and the lists.
pub(super) fn in_columns(pairs: &[Pair]) -> (Vec<u64>, Vec<u32>, Vec<ItemId>)
    ensures { spec.AreColumns pairs.now result.0 result.1 result.2 }
{
    columns_of(&distinct(&sorted(numbered(pairs))))
}

/// Each key above its id, which sorts as the pair does.
fn numbered(pairs: &[Pair]) -> Vec<u128>
    ensures value { result ≡ spec.numbers_for pairs.now }
    ensures fit { All (λ it. it.1 < 2 ^ 64) pairs.now }
{
    let mut numbers = Vec::with_capacity(pairs.len());
    for index in 0..pairs.len() {
        let (key, id) = pairs[index];
        numbers.push(key.to_bits() as u128 * WHOLE + id.to_bits() as u128);
    }
    numbers
}

fn sorted(mut numbers: Vec<u128>) -> Vec<u128>
    ensures moved { IsPermutation numbers result }
    ensures sorted { NeverFall result }
{
    numbers.sort_unstable();
    numbers
}

fn distinct(sorted: &[u128]) -> Vec<u128>
    requires { NeverFall sorted.now }
    ensures { spec.AreDistinct sorted.now result (length sorted.now) }
{
    let mut kept = Vec::with_capacity(sorted.len());
    for index in 0..sorted.len() {
        if index == 0 || sorted[index - 1] != sorted[index] {
            kept.push(sorted[index]);
        }
    }
    kept
}

fn columns_of(order: &[u128]) -> (Vec<u64>, Vec<u32>, Vec<ItemId>)
    requires { Rise order.now (length order.now) }
    ensures { spec.AreGrouped order.now result.0 result.1 result.2 (length order.now) }
{
    let (mut keys, mut starts) = (Vec::new(), Vec::new());
    let mut ids = Vec::with_capacity(order.len());
    for index in 0..order.len() {
        let both = order[index];
        if index == 0 || order[index - 1] / WHOLE != both / WHOLE {
            keys.push((both / WHOLE) as u64);
            starts.push(to_u32(index));
        }
        ids.push(ItemId::from_bits((both % WHOLE) as u64));
    }
    (keys, starts, ids)
}

/// Where each id is among those that are known, and then the others.
fn positions_of(ids: &[ItemId], known: &[ItemId]) -> (Vec<u32>, Vec<u64>)
    ensures {
        NeverFall known.now → spec.ArePlaced known.now result.1 ids.now result.0 (length ids.now)
    }
{
    let (mut listed, mut others) = (Vec::with_capacity(ids.len()), Others::new());
    let first = to_u32(known.len()) as usize;
    for index in 0..ids.len() {
        let position = match find(known, ids[index]) {
            Some(position) => position,
            None => first + others.position_of(ids[index]),
        };
        listed.push(to_u32(position));
    }
    let Others { ids, .. } = others;
    (listed, ids)
}

fn find(known: &[ItemId], id: ItemId) -> Option<usize>
    ensures { NeverFall known.now → IfSome result λ it. slice_get known.now it ≡ Some id }
{
    known.binary_search(&id).ok()
}

/// In the order in which they are first met.
#[derive(Drop)]
struct Others {
    ids: Vec<u64>,
    index: ItemIndex,
    ghost is_indexed: { spec.IsIndexed ids index },
}

impl Others {
    fn new() -> Self {
        Others {
            ids: Vec::new(),
            index: ItemIndex::new(),
        }
    }

    fn position_of(&mut self, id: ItemId) -> usize
        ensures found { slice_get self.new.ids result ≡ Some id }
        ensures keeps { spec.StayAt self.old.ids self.new.ids }
        ensures small { result < 2 ^ 63 }
    {
        if let Some(position) = self.index.get(id) {
            return position;
        }
        let position = self.ids.len();
        self.index.insert(id, position);
        self.ids.push(id.to_bits());
        position
    }
}
