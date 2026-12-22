// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loops of `cmp::blocks`, for loose comparisons.

use super::{LoosePartialEq, LoosePartialOrd};
use crate::cmp::blocks::{block_len, has_scalar_partial_order, is_word};

// ---- What is left of a long run, after the first few. Callers share these, and keep only a short loop.

#[inline(never)]
pub(super) fn contains<T: LoosePartialEq>(items: &[T], item: &T) -> bool
    requires { 16 ≤ length items.now }
{
    if let Some(found) = T::contains_in_bulk(items, item) {
        return found;
    }

    let (mut index, len) = (0, items.len());
    while index < len {
        if T::eq(&items[index], item) {
            return true;
        }
        index += 1;
    }
    false
}

/// Whether each element from this index on is in order after the one before. Words gain nothing from blocks.
#[inline(never)]
pub(super) fn is_sorted_from<A: LoosePartialOrd>(items: &[A], mut index: usize) -> bool
    requires { 0 < index × index ≤ length items.now }
{
    let (len, block) = (items.len(), block_len::<A>());
    if !is_word::<A>() && has_scalar_partial_order::<A>() {
        'blocks: while block <= len - index && !any_descends(items, index, index + block) {
            index += block;
        }
    }

    while index < len {
        if !A::le(&items[index - 1], &items[index]) {
            return false;
        }
        index += 1;
    }
    true
}

// ---- Blocks

#[inline]
fn any_descends<A: LoosePartialOrd>(items: &[A], start: usize, end: usize) -> bool
    requires { 0 < start × start ≤ end × end ≤ length items.now }
{
    let (earlier, later) = (items.split_at(start - 1).1, items.split_at(start).1);
    let (mut index, last, mut found) = (0, end - start, 0);
    while index < last {
        found |= !A::le(&earlier[index], &later[index]) as u64;
        index += 1;
    }
    found != 0
}
