//===-- Implementation header for qsort utilities ---------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Quicksort and quickselect, in place.

use super::heap::heap_sort;
use super::insertion::{MAX_INSERTION_LEN, insertion_sort, leading_run};
use super::network::{MAX_NETWORK_LEN, MAX_NETWORK_SIZE, sort_by_network};
use super::pivot::{choose_pivot, spend};
use super::{Order, Parts};
use crate::mem::size_of;
use crate::slice::edit::swap_unchecked;
use crate::slot::{Slot, with_slots};

/// A part this long is worth checking for being in order already.
const MIN_CHECKED_LEN: usize = 64;

pub(crate) fn unstable_sort<T, O: Order<T> + Drop>(items: &mut [T], mut order: O)
    requires serves { specs.sorting.Serves O-Order.serving order items.old }
    ensures permutes { specs.sort.Permutes items }
    ensures moves { specs.sort.Moves items }
    ensures sorts {
        (cmp : T → T → specs.cmp.Ordering)
        → specs.cmp.IsTotalOrder cmp × O-Order.goes_by order cmp
        → specs.cmp.IsSorted cmp items.new
    }
{
    sort_whole(items, &mut order);
}

fn sort_whole<T, O: Order<T>>(items: &mut [T], order: &mut O)
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          specs.sorting.Arranges specs.sorting.always_less cmp items.old items.new
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let len = items.len();
    if len <= MAX_INSERTION_LEN {
        return insertion_sort(items, order);
    }
    if is_one_run(len < MIN_CHECKED_LEN, items, order) {
        return;
    }
    quicksort(items, None, len, order);
}

/// No item is less than `floor`, which is an earlier pivot.
fn quicksort<T, O: Order<T>>(items: &mut [T], floor: Option<&T>, credit: usize, order: &mut O)
    requires serves { specs.sorting.Serves O-Order.serving order.old (specs.sorting.beside floor items.old) }
    ensures {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          ((least : T) → floor ≡ Some (record { now = least })
            → specs.sorting.Each (specs.cmp.IsAtMost cmp least) items.old)
          → specs.sorting.Arranges specs.sorting.always_less cmp items.old items.new
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let (len, is_small) = (items.len(), size_of::<T>() <= MAX_NETWORK_SIZE);
    if is_small & (len <= MAX_NETWORK_LEN) {
        return sort_by_network(items, order);
    }
    if !is_small & (len <= MAX_INSERTION_LEN) {
        return insertion_sort(items, order);
    }
    if credit == 0 {
        return heap_sort(items, order);
    }
    if is_one_run(len >= MIN_CHECKED_LEN, items, order) {
        return;
    }

    // A pivot that equals the floor is the least item. Those that tie with it go first, and are done.
    let chosen = choose_pivot(items, 0, len, order);
    if is_at_floor(&items[chosen], floor, order) {
        let middle = partition(items, chosen, len - 1, order);
        let rest = items.split_at_mut(middle).1;
        return quicksort(rest.split_at_mut(1).1, None, spend(credit), order);
    }

    let middle = partition(items, chosen, 0, order);
    let (lesser, rest) = items.split_at_mut(middle);
    let (pivot, greater) = rest.split_at_mut(1);
    quicksort(lesser, floor, spend(credit), order);
    quicksort(greater, Some(&pivot[0]), spend(credit), order);
}

/// If so, the items now rise. It says no without looking unless it `looks`.
#[inline]
fn is_one_run<T, O: Order<T>>(looks: bool, items: &mut [T], order: &mut O) -> bool
    requires { 2 ≤ length items.old }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          specs.sorting.Reorders specs.sorting.always_less items.old items.new
          × (result ≡ true → specs.sorting.Rises cmp items.new)
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    if !looks {
        return false;
    }
    let len = items.len();
    leading_run(items, order) == len
}

#[inline]
fn is_at_floor<T, O: Order<T>>(item: &T, floor: Option<&T>, order: &mut O) -> bool
    requires serves { specs.sorting.Serves O-Order.serving order.old (specs.sorting.beside floor [ item.now ]) }
    ensures {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          result ≡ true
          → (least : T) × (floor ≡ Some (record { now = least })) × specs.cmp.IsAtMost cmp item.now least
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    match floor {
        Some(least) => !order.is_less(least, item),
        None => false,
    }
}

#[track_caller]
pub(crate) fn select_nth<'a, T, O: Order<T> + Drop>(items: &'a mut [T], index: usize, mut order: O) -> Parts<'a, T>
    requires serves { specs.sorting.Serves O-Order.serving order items.old }
    ensures splits { specs.sort.SplitsAt items index result }
    ensures moves { specs.sort.MovesInto items result }
    ensures selects {
        (cmp : T → T → specs.cmp.Ordering)
        → specs.cmp.IsTotalOrder cmp × O-Order.goes_by order cmp
        → specs.sort.Selects cmp result
    }
    panics_only_if { length items.old ≤ index ⊎ bounds-panic }
{
    let len = items.len();
    if index >= len {
        crate::panicking::abort("index out of bounds");
    }
    select(items, index, len, &mut order);

    let (before, rest) = items.split_at_mut(index);
    let (chosen, after) = rest.split_at_mut(1);
    (before, &mut chosen[0], after)
}

fn select<T, O: Order<T>>(items: &mut [T], index: usize, credit: usize, order: &mut O)
    requires { index < length items.old }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          specs.sorting.Partitions specs.sorting.always_less cmp items.old items.new index
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    if items.len() <= MAX_INSERTION_LEN {
        return insertion_sort(items, order);
    }
    if credit == 0 {
        return heap_sort(items, order);
    }

    // Breaking ties by position splits equal items evenly.
    let chosen = choose_pivot(items, 0, items.len(), order);
    let middle = partition(items, chosen, chosen, order);
    if index == middle {
        return;
    }
    let (lesser, rest) = items.split_at_mut(middle);
    if index < middle {
        return select(lesser, index, spend(credit), order);
    }
    select(rest.split_at_mut(1).1, index - middle - 1, spend(credit), order);
}

/// Returns where the pivot ends up. Of the others, the first `ties` go before it if they tie with it.
/// Each item is swapped whatever it compares as, so nothing branches on that.
fn partition<T, O: Order<T>>(items: &mut [T], chosen: usize, ties: usize, order: &mut O) -> usize
    requires { chosen < length items.old × ties < length items.old }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures fits { result < length items.old }
    ensures pivot { specs.slot.get_elem? items.new result ≡ specs.slot.get_elem? items.old chosen }
    ensures partitions {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          specs.sorting.Partitions specs.sorting.always_less cmp items.old items.new result
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    swap_unchecked(items, 0, chosen);
    let (first, rest) = items.split_at_mut(1);
    let work = move |slots: &mut [Slot<T>]| -> usize
        requires full { specs.slot.IsFullAt slots.old 0 }
        requires fits { ties ≤ length rest.old }
        requires serves { specs.sorting.Serves O-Order.serving order.old (specs.slot.contents slots.old ++ rest.old) }
        ensures keeps { slots.new ≡ slots.old }
        ensures fits { result ≤ length rest.old × (length rest.new ≡ length rest.old) }
        ensures splits {
            (pivot : T) → specs.slice.HasAt slots.old 0 (Some pivot)
            → specs.sorting.Under O-Order.goes_by order
                (specs.sorting.IsSplitting rest.old rest.new pivot result (length rest.old))
        }
        ensures stays { specs.sorting.Stays O-Order.serving order }
    {
        let (rest, order) = (rest, order);
        let len = rest.len();

        // Out of its slot, the pivot can stay in registers. Then none of its fields is read behind a branch.
        let pivot = slots[0].take();
        let (mut lesser, mut index) = (0, 0);
        'earlier: while index < ties {
            let is_greater = order.is_less(&pivot, &rest[index]);
            swap_unchecked(rest, lesser, index);
            lesser += !is_greater as usize;
            index += 1;
        }
        'later: while index < len {
            let is_lesser = order.is_less(&rest[index], &pivot);
            swap_unchecked(rest, lesser, index);
            lesser += is_lesser as usize;
            index += 1;
        }
        slots[0].put(pivot);
        lesser
    };
    let lesser = with_slots(first, work);

    swap_unchecked(items, 0, lesser);
    lesser
}
