//===-- Implementation header for qsort utilities ---------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Choosing a pivot.
//!
//! The stable sort and `select` break a tie with the pivot by position, as the median here does. So equal
//! items split evenly, and the sort ends once a part has nothing else and is one run.

use super::Order;

/// The index of an item near the median of a range, from a sample of about the square root of its length.
pub(super) fn choose_pivot<T, O: Order<T>>(items: &[T], start: usize, end: usize, order: &mut O) -> usize
    requires { start < end × end ≤ length items.now }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.now }
    ensures fits { result < length items.now }
    ensures follows { specs.sorting.Under O-Order.goes_by order λ _. ⊤ }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let eighth = (end - start) / 8;
    let (mut first, mut second, mut third) = (start, start + 4 * eighth, start + 7 * eighth);
    if eighth >= 8 {
        first = choose_pivot(items, first, first + eighth, order);
        second = choose_pivot(items, second, second + eighth, order);
        third = choose_pivot(items, third, third + eighth, order);
    }

    let falls = is_less_apart(order, &items[second], &items[first]);
    let ends_lower = is_less_apart(order, &items[third], &items[first]);
    let then_falls = is_less_apart(order, &items[third], &items[second]);
    let later = if falls == then_falls { second } else { third };
    if falls == ends_lower { later } else { first }
}

/// For the few comparisons outside the loops, which needn't each have a copy of the order's code.
#[inline(never)]
pub(super) fn is_less_apart<T, O: Order<T>>(order: &mut O, left: &T, right: &T) -> bool
    requires serves { specs.sorting.Serves O-Order.serving order.old [ left.now, right.now ] }
    ensures { specs.sorting.Under O-Order.goes_by order λ cmp. specs.sorting.Answers cmp left.now right.now result }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    order.is_less(left, right)
}

/// A sort starts with its length as credit, and stops partitioning when it has none left.
/// That allows about 2.4 log₂ n levels.
#[inline]
pub(super) fn spend(credit: usize) -> usize
    ensures { 0 < credit → result < credit }
{
    credit / 4 * 3
}
