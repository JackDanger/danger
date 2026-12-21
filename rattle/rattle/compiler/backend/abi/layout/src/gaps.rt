// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the numbers that a tag in front leaves unused.

ghost { from Rattle.layout.specs.Internal.Tags use IsNarrow };
ghost {
  from Rattle.layout.specs.Internal.Variants use
    IsConsecutive, gap_after, gap_score, later_best, steps_to
};
ghost { from Rattle.layout.specs.Shape use niche_of };
ghost { from RattleLanguage.Bytes use range };
ghost { from RattleLanguage.Layout.Rules use largest, last_best, longest_gap };
ghost { from RattleLanguage.Layout.Scalars use niche };
ghost { from RattleLanguage.Options use any };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleUsable.Conditions use Each, are_distinct };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::layout::Niche;
use crate::tags::{modulus, wrap};
use crate::third_party::enum_layout::niches::niche_in_front;

/// The longest run of unused numbers. Of equals it is the one after the greatest, and otherwise the
/// lowest. `None` if a number is used twice.
///
/// This takes quadratic time, unless the numbers are 0, 1, 2 and so on.
#[inline]
pub(crate) fn longest_gap(size: u64, used: &[u64]) -> Option<Niche>
    requires narrow { IsNarrow size }
    requires used { Each (λ number. number < 256 ^ size) used.now }
    ensures {
        IfSome result λ gap.
          (niche_of gap ≡ niche (range 0 size) (longest_gap (256 ^ size) used.now))
          × (are_distinct used.now ≡ true)
    }
{
    let count = modulus(size);
    let taken = used.len() as u128;
    if taken == 0 {
        return Some(niche_in_front(size, 1, count - 1));
    }
    if taken > count {
        return None;
    }
    if is_consecutive(used) {
        return Some(niche_in_front(size, wrap(taken, count), count - taken));
    }
    if !are_distinct(used) {
        return None;
    }

    let (before, free) = search_gaps(count, used);
    Some(niche_in_front(size, wrap(before as u128 + 1, count), free))
}

#[inline]
fn is_consecutive(used: &[u64]) -> bool
    ensures { IsTrue result → IsConsecutive used.now }
{
    for index in 0..used.len() {
        if used[index] != index as u64 {
            return false;
        }
    }
    true
}

fn are_distinct(used: &[u64]) -> bool
    ensures { result ≡ are_distinct used.now }
{
    for index in 0..used.len() {
        if has_number(&used[index + 1..], used[index]) {
            return false;
        }
    }
    true
}

fn has_number(numbers: &[u64], wanted: u64) -> bool
    ensures { result ≡ any (eqb wanted) numbers.now }
{
    for number in numbers {
        if wanted == *number {
            return true;
        }
    }
    false
}

/// The number before the best gap, and the gap's length.
fn search_gaps(count: u128, used: &[u64]) -> (u64, u128)
    requires positive { 0 < count }
    requires small { count ≤ 2 ^ 64 }
    requires some_used { 0 < length used.now }
    requires used { Each (λ number. number < count) used.now }
    ensures short { result.1 < count }
    ensures best {
        last_best
          (gap_score count (largest (λ n. n) used.now))
          (map (gap_after count used.now) used.now)
        ≡ some result
    }
{
    let greatest = greatest_of(used);

    let mut best = gap_after(count, used, used[0]);
    for index in 1..used.len() {
        let gap = gap_after(count, used, used[index]);
        best = better_gap(count, greatest, best, gap);
    }
    best
}

fn better_gap(count: u128, greatest: u64, best: (u64, u128), later: (u64, u128)) -> (u64, u128)
    requires positive { 0 < count }
    requires small { count ≤ 2 ^ 64 }
    requires best { (best.0 < count) × (best.1 < count) }
    requires later { (later.0 < count) × (later.1 < count) }
    ensures value { result ≡ later_best (gap_score count greatest) best later }
    ensures short { (result.0 < count) × (result.1 < count) }
{
    if gap_score(count, greatest, later) < gap_score(count, greatest, best) {
        best
    } else {
        later
    }
}

fn gap_score(count: u128, greatest: u64, gap: (u64, u128)) -> u128
    requires positive { 0 < count }
    requires small { count ≤ 2 ^ 64 }
    requires short { (gap.0 < count) × (gap.1 < count) }
    ensures { result ≡ gap_score count greatest gap }
{
    gap.1 * count + steps_to(count, gap.0, greatest)
}

fn greatest_of(numbers: &[u64]) -> u64
    ensures { result ≡ largest (λ n. n) numbers.now }
{
    let mut greatest: u64 = 0;
    for number in numbers {
        greatest = greatest.max(*number);
    }
    greatest
}

fn gap_after(count: u128, used: &[u64], from: u64) -> (u64, u128)
    requires positive { 0 < count }
    requires small { count ≤ 2 ^ 64 }
    requires some_used { 0 < length used.now }
    requires from { from < count }
    ensures value { result ≡ gap_after count used.now from }
    ensures short { (result.0 < count) × (result.1 < count) }
{
    let mut free = count;
    for number in used {
        free = free.min(steps_to(count, from, *number));
    }
    (from, free)
}

/// How many numbers come after `from` and before `to`.
#[inline]
fn steps_to(count: u128, from: u64, to: u64) -> u128
    requires from { from < count }
    requires small { count ≤ 2 ^ 64 }
    ensures { result ≡ steps_to count from to }
{
    wrap(to as u128 + count - from as u128 - 1, count)
}
