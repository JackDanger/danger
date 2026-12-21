// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparing runs of scalars a block at a time.
//!
//! A block has no early exit, so an optimizer can test its elements side by side. That calls `eq` past the
//! first element that decides. The proofs hold for any element type, but only a scalar's `eq` is cheap and has
//! no effect to observe, so only those go by blocks.
//!
//! Two things are shaped for O3. It finds lanes in a short loop over words only if that starts at an index that
//! it doesn't know, and in one over narrower elements only if it starts at 0. And a word's mark fills its lane.

use super::Ordering;
use crate::intrinsics;
use crate::lang::rust::LoosePartialOrd;
use crate::slice::empty;

/// The shortest run that a search or a test of order passes by blocks.
pub(crate) const LEAST: usize = 32;

/// How many elements those look at in turn first, since the answer often comes early.
pub(crate) const NEAR: usize = 4;

/// The smallest block.
pub(crate) const STEP: usize = 16;

pub(crate) const FULL_LANE: u64 = 0xffff_ffff_ffff_ffff;

/// A scalar's own comparisons. The methods that compare in bulk rest on these, so they can't be those of their traits.
pub(crate) trait Scalar {
    ghost same: { Self → Self → Bool };
    ghost order: { Self → Self → Option specs.cmp.Ordering };
    ghost ties: { (x y : Self) → same x y ≡ specs.cmp.is_tie (order x y) };

    fn same(&self, other: &Self) -> bool
        ensures { result ≡ same self.now other.now };

    fn order(&self, other: &Self) -> Option<Ordering>
        ensures { result ≡ order self.now other.now };
}

/// A byte, of which vectors hold many. An optimizer isn't needed to find these lanes.
pub(crate) trait InLanes: Scalar {
    /// A bit for each of the 16 before `end` that is the item.
    fn marks_of_step(items: &[Self], item: &Self, end: usize) -> u64
        requires { (16 ≤ end) × (end ≤ length items.now) }
        ensures { result ≡ 0 → specs.runs.NoneBetween (λ x. Self-Scalar.same x item.now) items.now (end - 16) end };

    /// The same for 32.
    fn marks_of_two(items: &[Self], item: &Self, end: usize) -> u64
        requires { (32 ≤ end) × (end ≤ length items.now) }
        ensures { result ≡ 0 → specs.runs.NoneBetween (λ x. Self-Scalar.same x item.now) items.now (end - 32) end };
}

// ---- Whole runs, of which each scalar has a copy

#[inline]
pub(super) fn are_equal<A: Scalar>(left: &[A], right: &[A]) -> bool
    requires { 16 ≤ length left.now × (length left.now ≡ length right.now) }
    ensures { result ≡ specs.cmp.list_eq A-Scalar.same left.now right.now }
{
    let (mut index, differ) = if start_alike(left, right) { pass_equal(left, right, false) } else { (0, false) };
    if differ {
        return false;
    }

    let len = left.len();
    while index < len {
        if !A::same(&left[index], &right[index]) {
            return false;
        }
        index += 1;
    }
    true
}

#[inline]
pub(super) fn partial_order<A: Scalar>(left: &[A], right: &[A]) -> Option<Ordering>
    requires { 16 ≤ length left.now × 16 ≤ length right.now }
    ensures { result ≡ specs.cmp.list_partial_cmp A-Scalar.order left.now right.now }
{
    let (ours, theirs) = (left.len(), right.len());
    let mut index = if start_alike(left, right) { pass_equal(left, right, true).0 } else { 0 };
    while index < ours && index < theirs {
        match A::order(&left[index], &right[index])? {
            Ordering::Equal => index += 1,
            unequal => return Some(unequal),
        }
    }
    Some(Ord::cmp(&ours, &theirs))
}

/// Runs that differ usually do so early.
#[inline]
fn start_alike<A: Scalar>(left: &[A], right: &[A]) -> bool
    requires { 4 ≤ length left.now × 4 ≤ length right.now }
{
    A::same(&left[0], &right[0])
        && A::same(&left[1], &right[1])
        && A::same(&left[2], &right[2])
        && A::same(&left[3], &right[3])
}

#[inline]
pub(super) fn has<A: Scalar>(items: &[A], item: &A) -> bool
    requires { 16 ≤ length items.now }
    ensures { (result ≡ true) ↔ specs.search.HasAny (λ x. A-Scalar.same x item.now) items.now }
{
    let (mut index, found) = pass_unequal(items, item);
    if found {
        return true;
    }

    let len = items.len();
    while index < len {
        if A::same(&items[index], item) {
            return true;
        }
        index += 1;
    }
    false
}

#[inline]
pub(super) fn has_in_lanes<A: InLanes>(items: &[A], item: &A) -> bool
    requires { 16 ≤ length items.now }
    ensures { (result ≡ true) ↔ specs.search.HasAny (λ x. A-Scalar.same x item.now) items.now }
{
    let (mut index, len) = (0, items.len());
    'blocks: while 128 <= len - index && !may_have(items, item, index + 128) {
        index += 128;
    }
    'steps: while STEP <= len - index && A::marks_of_step(items, item, index + STEP) == 0 {
        index += STEP;
    }
    // The last step may overlap what has passed.
    if len - index < STEP && A::marks_of_step(items, item, len) == 0 {
        return false;
    }

    'rest: while index < len {
        if A::same(&items[index], item) {
            return true;
        }
        index += 1;
    }
    false
}

/// Whether the block before `end` may have the item.
#[inline]
fn may_have<A: InLanes>(items: &[A], item: &A, end: usize) -> bool
    requires { (128 ≤ end) × (end ≤ length items.now) }
    ensures {
        result ≡ false → specs.runs.NoneBetween (λ x. A-Scalar.same x item.now) items.now (end - 128) end
    }
{
    let earlier = A::marks_of_two(items, item, end - 96) | A::marks_of_two(items, item, end - 64);
    let later = A::marks_of_two(items, item, end - 32) | A::marks_of_two(items, item, end);
    earlier | later != 0
}

// ---- What is left of a long run, after the first few. Callers share these, and keep only a short loop.

#[inline(never)]
pub(crate) fn contains<A: PartialEq>(items: &[A], item: &A) -> bool
    requires { 16 ≤ length items.now }
    ensures { (result ≡ true) ↔ specs.search.HasAny (λ x. A-PartialEq.eq x item.now) items.now }
{
    if let Some(found) = A::contains_in_bulk(items, item) {
        return found;
    }

    let (mut index, len) = (0, items.len());
    while index < len {
        if A::eq(&items[index], item) {
            return true;
        }
        index += 1;
    }
    false
}

/// Whether each element from this index on is in order after the one before. Words gain nothing from blocks.
#[inline(never)]
pub(crate) fn is_sorted_from<A: PartialOrd>(items: &[A], mut index: usize) -> bool
    requires { 0 < index × index ≤ length items.now }
    ensures {
        let AreInOrder = specs.search.AllNeighbors (λ x y. specs.cmp.is_le (A-PartialOrd.partial_cmp x y)) items.now in
        AreInOrder index → ((result ≡ true) ↔ AreInOrder (length items.now))
    }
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

/// Passes what is equal at the front. It gives how far it got, and whether it stopped for a difference. That is
/// within a step of there, or a block unless it `narrows`. Otherwise less than half a step is left.
#[inline]
fn pass_equal<A: Scalar>(left: &[A], right: &[A], narrows: bool) -> (usize, bool)
    requires { 16 ≤ length left.now × 16 ≤ length right.now }
    ensures inside { result.0 ≤ length left.now × result.0 ≤ length right.now }
    ensures passed { specs.runs.Agree A-Scalar.same left.now right.now 0 result.0 }
    ensures stopped { result.1 ≡ true → specs.runs.Differ A-Scalar.same left.now right.now }
{
    let (len, block) = (left.len().min(right.len()), block_len::<A>());
    let (mut done, mut may_leap) = (0, !is_word::<A>());
    while STEP / 2 <= len - done {
        // A block waits until as much has passed, so that little is tested in vain.
        if may_leap && block <= done && block <= len - done {
            if !any_differs(left, right, done, done + block) {
                done += block;
                continue;
            }
            if !narrows {
                return (done, true);
            }
            may_leap = false;
        }

        // The last step may overlap what has passed.
        let from = done.min(len - STEP);
        if any_differs(left, right, from, from + STEP) {
            return (done, true);
        }
        done = from + STEP;
    }
    (done, false)
}

/// Passes what differs from the item in the same way, and gives whether it found a match.
#[inline]
fn pass_unequal<A: Scalar>(items: &[A], item: &A) -> (usize, bool)
    requires { 16 ≤ length items.now }
    ensures inside { result.0 ≤ length items.now }
    ensures passed { specs.runs.NoneBetween (λ x. A-Scalar.same x item.now) items.now 0 result.0 }
    ensures stopped { result.1 ≡ true → specs.search.HasAny (λ x. A-Scalar.same x item.now) items.now }
{
    // This reads the item before the loops, so that they needn't.
    if A::same(&items[0], item) {
        return (0, true);
    }

    let (len, block, may_leap) = (items.len(), block_len::<A>(), !is_word::<A>());
    let mut done = 0;
    while STEP / 2 <= len - done {
        if may_leap && block <= done && block <= len - done {
            if any_matches(items, item, done, done + block) {
                return (done, true);
            }
            done += block;
            continue;
        }

        let from = done.min(len - STEP);
        if any_matches(items, item, from, from + STEP) {
            return (done, true);
        }
        done = from + STEP;
    }
    (done, false)
}

#[inline]
fn any_differs<A: Scalar>(left: &[A], right: &[A], start: usize, end: usize) -> bool
    requires { start ≤ end × end ≤ length left.now × end ≤ length right.now }
    ensures none { result ≡ false → specs.runs.Agree A-Scalar.same left.now right.now start end }
    ensures some { result ≡ true → specs.runs.Differ A-Scalar.same left.now right.now }
{
    let is_word = is_word::<A>();
    let skipped = if is_word { 0 } else { start };
    let (ours, theirs) = (left.split_at(skipped).1, right.split_at(skipped).1);
    let (mut index, last, mut found) = (start - skipped, end - skipped, 0);
    while index < last {
        let differs = !A::same(&ours[index], &theirs[index]);
        found |= if !is_word { differs as u64 } else if differs { FULL_LANE } else { 0 };
        index += 1;
    }
    found != 0
}

#[inline]
fn any_matches<A: Scalar>(items: &[A], item: &A, start: usize, end: usize) -> bool
    requires { start ≤ end × end ≤ length items.now }
    ensures none {
        result ≡ false → specs.runs.NoneBetween (λ x. A-Scalar.same x item.now) items.now start end
    }
    ensures some { result ≡ true → specs.search.HasAny (λ x. A-Scalar.same x item.now) items.now }
{
    let is_word = is_word::<A>();
    let skipped = if is_word { 0 } else { start };
    let rest = items.split_at(skipped).1;
    let (mut index, last, mut found) = (start - skipped, end - skipped, 0);
    while index < last {
        let matches = A::same(&rest[index], item);
        found |= if !is_word { matches as u64 } else if matches { FULL_LANE } else { 0 };
        index += 1;
    }
    found != 0
}

#[inline]
fn any_descends<A: PartialOrd>(items: &[A], start: usize, end: usize) -> bool
    requires { 0 < start × start ≤ end × end ≤ length items.now }
    ensures {
        let AreInOrder = specs.search.AllNeighbors (λ x y. specs.cmp.is_le (A-PartialOrd.partial_cmp x y)) items.now in
        result ≡ false → AreInOrder start → AreInOrder end
    }
{
    let (earlier, later) = (items.split_at(start - 1).1, items.split_at(start).1);
    let (mut index, last, mut found) = (0, end - start, 0);
    while index < last {
        found |= !A::le(&earlier[index], &later[index]) as u64;
        index += 1;
    }
    found != 0
}

/// As many as fill 128 bytes. A step of words does so already.
#[inline]
pub(crate) fn block_len<A>() -> usize
    ensures { 0 < result }
{
    match size::<A>() {
        1 => 128,
        2 => 64,
        _ => 32,
    }
}

#[inline]
pub(crate) fn is_word<A>() -> bool {
    size::<A>() == 8
}

/// A scalar may have a named order, which needn't tie what is `==`.
#[inline]
pub(crate) fn has_scalar_partial_order<A: LoosePartialOrd>() -> bool {
    !matches!(A::partial_cmp_in_bulk(empty(), empty()), Err(false))
}

#[inline]
fn size<A>() -> usize {
    intrinsics::size_of::<A>()
}
