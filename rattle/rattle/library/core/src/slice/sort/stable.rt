// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A quicksort through a buffer, which keeps equal items in order. Where it finds a long run, it merges.

use super::Order;
use super::insertion::{MAX_INSERTION_LEN, insertion_sort, leading_run};
use super::merge::{either, merge, move_run};
use super::pivot::{choose_pivot, spend};
use crate::mem::size_of;
use crate::slot::{Slot, with_slots};

const MIN_RUN_LEN: usize = 32;

/// Past this size, the buffer has room for only half of the items.
const MAX_WHOLE_BYTES: usize = 8_000_000;

/// How many spare slots to give `sort_stably`.
pub fn spare_len<T>(len: usize) -> usize
    ensures { specs.sorting.IsEnough len result }
{
    if len <= MAX_INSERTION_LEN {
        return 0;
    }
    if size_of::<T>() <= MAX_WHOLE_BYTES / len { len } else { len - len / 2 }
}

pub fn sort_stably<T, O: Order<T> + Drop>(items: &mut [T], spare: &mut [Slot<T>], mut order: O)
    requires { specs.sorting.IsEnough (length items.old) (length spare.old) }
    requires serves { specs.sorting.Serves O-Order.serving order items.old }
    ensures permutes { specs.sort.Permutes items }
    ensures moves { specs.sort.Moves items }
    ensures sorts {
        (cmp : T → T → specs.cmp.Ordering)
        → specs.cmp.IsTotalOrder cmp × O-Order.goes_by order cmp
        → specs.sort.Sorts cmp items
    }
{
    let len = items.len();
    stable_sort(items, len, spare, len, &mut order);
}

fn stable_sort<T, O: Order<T>>(items: &mut [T], len: usize, spare: &mut [Slot<T>], credit: usize, order: &mut O)
    requires { (len ≡ length items.old) × specs.sorting.IsEnough len (length spare.old) }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures { specs.sorting.Under O-Order.goes_by order λ cmp. specs.sorting.Arranges cmp cmp items.old items.new }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let room = spare.len();
    if len <= MAX_INSERTION_LEN {
        return insertion_sort(items, order);
    }
    let run = leading_run(items, order);
    if run == len {
        return;
    }

    if (run < MIN_RUN_LEN) & (credit > 0) & (len <= room) {
        let middle = partition(items, spare, order);
        let (lesser, rest) = items.split_at_mut(middle);
        stable_sort(lesser, middle, spare, spend(credit), order);
        stable_sort(rest.split_at_mut(1).1, len - middle - 1, spare, spend(credit), order);
        return;
    }

    let mut middle = if run < room { run } else { room };
    if middle < len / 2 {
        middle = len / 2;
        stable_sort(items.split_at_mut(middle).0, middle, spare, credit, order);
    }
    stable_sort(items.split_at_mut(middle).1, len - middle, spare, credit, order);
    merge(items, middle, spare, order);
}

/// Returns where the pivot ends up. The items that go after it wait in `spare`.
fn partition<T, O: Order<T>>(items: &mut [T], spare: &mut [Slot<T>], order: &mut O) -> usize
    requires { 0 < length items.old × length items.old ≤ length spare.old }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures fits { result < length items.old }
    ensures partitions {
        specs.sorting.Under O-Order.goes_by order λ cmp. specs.sorting.Partitions cmp cmp items.old items.new result
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let chosen = choose_pivot(items, 0, items.len(), order);
    let work = move |slots: &mut [Slot<T>]| -> usize
        requires full { specs.sorting.IsFilled slots.old }
        requires fits { chosen < length slots.old × length slots.old ≤ length spare.old }
        requires serves { specs.sorting.Serves O-Order.serving order.old (specs.slot.contents slots.old) }
        ensures full { specs.sorting.IsFilled slots.new }
        ensures fits { result < length slots.old }
        ensures partitions {
            specs.sorting.Under O-Order.goes_by order λ cmp.
              specs.sorting.Partitions cmp cmp (specs.slot.contents slots.old) (specs.slot.contents slots.new) result
        }
        ensures stays { specs.sorting.Stays O-Order.serving order }
    {
        let (spare, order) = (spare, order);
        let len = slots.len();
        let pivot = slots[chosen].take();

        let (mut kept, mut moved, mut index) = (0, 0, 0);
        'earlier: while index < chosen {
            let stays = !order.is_less(&pivot, slots[index].get());
            let item = slots[index].take();
            either(stays, &mut slots[kept], &mut spare[moved]).put(item);
            kept += stays as usize;
            moved += !stays as usize;
            index += 1;
        }
        index += 1;
        'later: while index < len {
            let stays = order.is_less(slots[index].get(), &pivot);
            let item = slots[index].take();
            either(stays, &mut slots[kept], &mut spare[moved]).put(item);
            kept += stays as usize;
            moved += !stays as usize;
            index += 1;
        }

        slots[kept].put(pivot);
        move_run(spare, 0, slots, kept + 1, moved);
        kept
    };
    with_slots(items, work)
}
