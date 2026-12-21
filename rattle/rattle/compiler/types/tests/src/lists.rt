// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use encoding::{Numbers, Words};
use types::{Listings, SharedLists};

type Pairs = Vec<(ItemId, ItemId)>;

fn id(number: u64) -> ItemId {
    ItemId::from_bits(number.wrapping_mul(0x9e37_79b9_7f4a_7c15))
}

/// Each key from `first` on has the ids that divide it, past an offset of the library's own.
fn pairs(first: u64, count: u64, offset: u64) -> Pairs {
    let mut all = Vec::new();
    for key in first..first + count {
        all.extend(
            (1..6u64)
                .filter(|it| key % it == 0)
                .map(|it| (id(key), id(offset + it))),
        );
    }
    all
}

/// A reader knows every other id.
fn from_file(pairs: &Pairs) -> Listings {
    let mut known: Vec<ItemId> = pairs.iter().map(|it| it.1).collect();
    known.sort_unstable();
    known.dedup();
    let known: Vec<ItemId> = known.into_iter().step_by(2).collect();
    let words: Vec<u64> = known.iter().map(|it| it.to_bits()).collect();
    Listings::from_stored(Listings::stored(pairs.clone(), &known), Words::of(&words)).expect(
        "they are in order",
    )
}

fn list_in(all: &[&Pairs], key: ItemId) -> Vec<ItemId> {
    let every = all.iter().flat_map(|it| it.iter());
    let mut ids: Vec<ItemId> = every.filter(|it| it.0 == key).map(|it| it.1).collect();
    ids.sort_unstable();
    ids.dedup();
    ids
}

fn has_lists_of(listings: &[&Listings], all: &[&Pairs]) -> bool {
    let shards = SharedLists::of(listings).shards(2);
    (0..300u64).all(|key| shards.of(id(key)).get(id(key)) == list_in(all, id(key)).as_slice())
}

#[test]
fn a_files_lists_are_those_that_were_made() {
    let all = pairs(1, 100, 1000);
    let (made, read) = (Listings::new(all.clone()), from_file(&all));
    for key in 0..120u64 {
        let (mut these, mut those) = (Vec::new(), Vec::new());
        made.push_list(id(key), &mut these);
        read.push_list(id(key), &mut those);
        assert!(these == those && these == list_in(&[&all], id(key)));
    }
}

#[test]
fn libraries_that_share_keys_join_their_lists_in_any_order() {
    let (a, b) = (pairs(1, 120, 1000), pairs(100, 120, 2000));
    let (c, none) = (pairs(110, 5, 1000), Vec::new());
    let all = [&a, &b, &c];
    let (x, y, z) = (from_file(&a), from_file(&b), from_file(&c));
    let (empty, made) = (from_file(&none), Listings::new(c.clone()));
    assert!(has_lists_of(&[&x, &y, &z, &empty], &all));
    assert!(has_lists_of(&[&empty, &made, &y, &x], &all));
    assert!(has_lists_of(&[&y], &[&b]) && has_lists_of(&[], &[]));
}

#[test]
fn lists_that_overlap_are_refused() {
    let ((keys, _), lists) = Listings::stored(pairs(1, 9, 1000), &[]);
    let falling = Numbers::columns(&[0, 1, 2, 3, 4, 5, 9, 7, 8]);
    assert!(Listings::from_stored(((keys, falling), lists), Words::of(&[])).is_none());
}
