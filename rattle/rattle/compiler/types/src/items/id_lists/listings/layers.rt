// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Several libraries' lists as one.

ghost { use Rattle.types.specs.Internal.Layered as spec };

use super::writing::{in_columns, keys_of};
use super::{Listings, Pair, Table};
use base::checked::to_u32;
use base::{ItemId, ItemIndex};
use encoding::Keys;
use std::sync::Arc;

/// The two longest aren't copied, but for the keys that another has too.
#[derive(Drop)]
pub(super) struct Layers {
    longest: Arc<Table>,
    second: Arc<Table>,
    others: Joined,
    /// Says which of them may have a key that starts with these 16 bits.
    marks: Vec<u8>,
    ghost has_marks: {
        (length marks ≡ 65536)
          × spec.AreMarked marks longest.keys.keys 1
          × spec.AreMarked marks second.keys.keys 2
          × spec.AreMarked marks others.keys.keys 3
    },
}

const IN_LONGEST: u8 = 1;

const IN_SECOND: u8 = 2;

const IN_ANY: u8 = 3;

/// Lists in the order of their keys.
#[derive(Drop)]
struct Joined {
    keys: Keys,
    /// Where each list starts, and where the last ends.
    starts: Vec<u32>,
    ids: Vec<ItemId>,
    ghost has_lists: { spec.HasLists keys.keys starts ids },
}

impl Layers {
    pub(super) fn of(longest: Arc<Table>, second: Arc<Table>, others: &[&Listings]) -> Self
        ensures { spec.Joins result longest second (spec.all_pairs others.now) }
    {
        let mut marks = Vec::new();
        marks.resize_with_copies(0x1_0000, 0u8);
        mark_all(&mut marks, &longest.keys, IN_LONGEST);
        let unfiled = unfiled(&longest, &second, &pairs_of(others));
        let others = Joined::of(&to_join(&longest, &second, &unfiled, &marks));
        mark_all(&mut marks, &second.keys, IN_SECOND);
        mark_all(&mut marks, &others.keys, IN_ANY);
        Layers {
            longest,
            second,
            others,
            marks,
        }
    }

    #[inline(always)]
    pub(super) fn get(&self, key: ItemId) -> Option<&[ItemId]>
        ensures { spec.ids_in result ≡ spec.layered self.now key }
    {
        match self.marks[mark_of(key)] {
            0 => None,
            IN_LONGEST => self.longest.get(key),
            IN_SECOND => self.second.get(key),
            _ => self.get_from_any(key),
        }
    }

    #[inline(never)]
    fn get_from_any(&self, key: ItemId) -> Option<&[ItemId]>
        ensures { spec.ids_in result ≡ spec.layered self.now key }
    {
        if let Some(ids) = self.others.list(key) {
            return Some(ids);
        }
        match self.longest.get(key) {
            Some(ids) => Some(ids),
            None => self.second.get(key),
        }
    }
}

#[inline(always)]
fn mark_of(key: ItemId) -> usize
    ensures value { result ≡ key / 2 ^ 48 }
    ensures small { result < 65536 }
{
    (key.to_bits() / 0x1_0000_0000_0000) as usize
}

fn mark_all(marks: &mut Vec<u8>, keys: &Keys, mark: u8)
    requires { length marks.old ≡ 65536 }
    ensures marked { (length marks.new ≡ 65536) × spec.AreMarked marks.new keys.now.keys mark }
    ensures keeps { spec.StayAllowed marks.old marks.new }
{
    for position in 0..keys.len() {
        let at = mark_of(ItemId::from_bits(keys.get(position)));
        marks[at] = if marks[at] == 0 || marks[at] == mark {
            mark
        } else {
            IN_ANY
        };
    }
}

fn pairs_of(all: &[&Listings]) -> Vec<Pair>
    ensures { result ≡ spec.all_pairs all.now }
{
    let mut pairs = Vec::new();
    for index in 0..all.len() {
        all[index].push_pairs(&mut pairs);
    }
    pairs
}

/// A library that another one exports again adds few pairs.
fn unfiled(longest: &Table, second: &Table, pairs: &[Pair]) -> Vec<Pair>
    ensures { spec.AreUnfiled longest.now second.now pairs.now result (length pairs.now) }
{
    let mut kept = Vec::new();
    for index in 0..pairs.len() {
        let (key, id) = pairs[index];
        if !files(second, key, id) && !files(longest, key, id) {
            kept.push((key, id));
        }
    }
    kept
}

/// It may miss an id in a list that doesn't rise.
fn files(table: &Table, key: ItemId, id: ItemId) -> bool
    ensures { result ≡ true → spec.Files table.now key id }
{
    let Some(position) = table.find(key) else {
        return false;
    };
    let (mut low, mut high) = (table.lists.start(position), table.lists.start(position + 1));
    while low < high {
        let middle = low + (high - low) / 2;
        match table.lists.id(middle) {
            Some(found) if found == id => return true,
            Some(found) if found < id => low = middle + 1,
            _ => high = middle,
        }
    }
    false
}

/// These, with the tables' lists for their keys and for the keys that both tables have.
fn to_join(longest: &Table, second: &Table, others: &[Pair], marks: &[u8]) -> Vec<Pair>
    requires { (length marks.now ≡ 65536) × spec.AreMarked marks.now longest.now.keys.keys 1 }
    ensures { spec.AreToJoin longest.now second.now others.now result }
{
    let (mut pairs, mut taken) = (Vec::new(), ItemIndex::new());
    pairs.extend_from_copies(others);
    'others: for index in 0..others.len() {
        take(
            longest,
            second,
            others,
            others[index].0,
            &mut pairs,
            &mut taken,
        );
    }
    'second: for position in 0..second.keys.len() {
        let key = ItemId::from_bits(second.keys.get(position));
        if marks[mark_of(key)] != 0 && longest.find(key).is_some() {
            take(longest, second, others, key, &mut pairs, &mut taken);
        }
    }
    pairs
}

fn take(
    longest: &Table,
    second: &Table,
    _others: &[Pair],
    key: ItemId,
    pairs: &mut Vec<Pair>,
    taken: &mut ItemIndex,
)
    requires { spec.AreTaken longest.now second.now _others.now pairs.old taken.old }
    ensures taken { spec.AreTaken longest.now second.now _others.now pairs.new taken.new }
    ensures has { spec.IsTaken taken.new key }
    ensures keeps { (other : ℕ) → spec.IsTaken taken.old other → spec.IsTaken taken.new other }
{
    if taken.get(key).is_none() {
        taken.insert(key, 0);
        push_pairs(longest, key, pairs);
        push_pairs(second, key, pairs);
    }
}

fn push_pairs(table: &Table, key: ItemId, pairs: &mut Vec<Pair>)
    ensures { pairs.new ≡ pairs.old ++ spec.pairs_at table.now key }
{
    if let Some(position) = table.find(key) {
        table.push_pairs_at(position, pairs);
    }
}

impl Joined {
    fn of(pairs: &[Pair]) -> Self
        ensures { spec.IsJoined result pairs.now }
    {
        let (keys, mut starts, ids) = in_columns(pairs);
        starts.push(to_u32(ids.len()));
        Joined {
            keys: keys_of(&keys),
            starts,
            ids,
        }
    }

    #[inline(always)]
    fn list(&self, key: ItemId) -> Option<&[ItemId]>
        ensures { spec.found_in result ≡ spec.joined self.now key }
    {
        let position = self.keys.position(key.to_bits())?;
        let (start, end) = (self.starts[position], self.starts[position + 1]);
        Some(&self.ids[start as usize..end as usize])
    }
}
