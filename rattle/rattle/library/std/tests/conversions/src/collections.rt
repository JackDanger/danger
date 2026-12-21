// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What collections are made from.

use std::collections::linked_list::IterMut;
use std::collections::{BinaryHeap, HashMap, HashSet, LinkedList};

fn copied_in(list: &mut LinkedList<u8>, heap: &mut BinaryHeap<u8>, item: &u8)
    ensures { (list.new ≡ list.old ++ [ item.now ]) × specs.Perm heap.new (item.now ∷ heap.old) }
{
    Extend::extend_one(list, item);
    Extend::extend_one(heap, item);
}

fn lent(list: &mut LinkedList<u8>)
    ensures { list.old ≡ [ 1, 2 ] → list.new ≡ [ 7, 2 ] }
{
    let Some(first) = list.iter_mut().next() else { return };
    *first = 7;
}

fn lent_last(items: &mut IterMut<'_, u8>)
    ensures { (items.old.rest.old ≡ []) ⊎ (items.old.rest.new ≡ items.new.rest.new ++ [ 9 ]) }
{
    let Some(last) = items.next_back() else { return };
    *last = 9;
}

fn unboxed(items: Box<[u8; 2]>) -> usize
    ensures { result ≡ length items }
{
    items.into_iter().len()
}

#[partial]
fn last_value() -> u8
    ensures { result ≡ 7 }
{
    let map = HashMap::from([(1u8, 5u8), (2, 6), (1, 7)]);
    map[&1]
}

#[partial]
fn members() -> (bool, bool)
    ensures { result ≡ (true, false) }
{
    let set = HashSet::from([1u8, 2]);
    (set.contains(&2), set.contains(&3))
}
