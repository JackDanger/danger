// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening and closing a place among a row's entries.
//!
//! Moving just the right entries ends in a branch that the processor guesses wrong, and it finds that out only
//! after the search that gave the index. So a steady shift has no such branch: it rewrites every slot, each from its
//! neighbor or from itself. That pays only for light entries. Others move a key and a value in each turn of one loop,
//! so there is just one such branch.

ghost { from Rattle.std.specs.Collections.Nodes.Rows use KeepsAfter, KeepsBefore, Lowers, Raises };
ghost { from Rattle.core.specs.Unsafe.Slot use Gains, IsOutside };

use crate::intrinsics;
use core::mem::size_of;
use core::slice::chunk_at_mut;
use core::slot::{Slot, move_from};

/// No larger item is shifted steadily, so a frame needs no room for a chunk of them.
const LIGHT: usize = 16;

/// An item of more bytes than this moves straight from slot to slot.
const BULKY: usize = 64;

/// A steady shift moves this many slots at once, in a row of more than `FEW` entries. A dev build would move eight
/// words one at a time.
const CHUNK: usize = 16;
const FEW: usize = 15;

const UP: bool = true;
const DOWN: bool = false;

/// Whether rewriting all of a row costs less than a branch that is guessed wrong.
#[inline(always)]
pub(super) fn is_light<K, V>() -> bool {
    size_of::<K>().wrapping_add(size_of::<V>()) <= LIGHT
}

#[inline(always)]
pub(super) fn open<K, V>(keys: &mut [Slot<K>], values: &mut [Slot<V>], index: usize, len: usize)
    requires { index ≤ len × len < length keys.old × (length values.old ≡ length keys.old) }
    ensures keeps { KeepsBefore keys.old keys.new index × KeepsBefore values.old values.new index }
    ensures keys { Raises keys.old keys.new (index + 1) (len + 1) }
    ensures values { Raises values.old values.new (index + 1) (len + 1) }
{
    let is_steady = is_light::<K, V>();
    if is_steady && len > FEW && keys.len() - index > CHUNK {
        raise_chunks(keys, index);
        return raise_chunks(values, index);
    }
    let start = if is_steady && len <= FEW { 0 } else { index };
    raise(keys, values, start, index, len);
}

/// The slot at `last` is the one that is left over.
#[inline(always)]
pub(super) fn close<K, V>(keys: &mut [Slot<K>], values: &mut [Slot<V>], index: usize, last: usize)
    requires { index ≤ last × last < length keys.old × (length values.old ≡ length keys.old) }
    ensures keeps { KeepsBefore keys.old keys.new index × KeepsBefore values.old values.new index }
    ensures keys { Lowers keys.old keys.new index last }
    ensures values { Lowers values.old values.new index last }
{
    let is_steady = is_light::<K, V>() && (last <= FEW || index < last);
    if is_steady && last > FEW && keys.len() - index > CHUNK {
        lower_chunks(keys, index);
        return lower_chunks(values, index);
    }
    let start = if is_steady && last <= FEW { 0 } else { index };
    lower(keys, values, start, index, last);
}

/// Rewrites the entries from `end` down to the one after `start`. Those after the index come from a slot earlier.
#[inline(always)]
pub(super) fn raise<K, V>(
    keys: &mut [Slot<K>],
    values: &mut [Slot<V>],
    start: usize,
    index: usize,
    end: usize,
)
    requires { start ≤ index × index ≤ end × end < length keys.old × end < length values.old }
    ensures keeps { KeepsBefore keys.old keys.new index × KeepsBefore values.old values.new index }
    ensures keys { Raises keys.old keys.new (index + 1) (end + 1) }
    ensures values { Raises values.old values.new (index + 1) (end + 1) }
    ensures rest { KeepsAfter keys.old keys.new end × KeepsAfter values.old values.new end }
{
    let mut place = end;
    while place > start {
        let from = place - (index < place) as usize;
        carry(keys, from, place, UP);
        carry(values, from, place, UP);
        place -= 1;
    }
}

/// Rewrites the entries from `start` up to `end`. Those from the index on come from a slot later.
#[inline(always)]
pub(super) fn lower<K, V>(
    keys: &mut [Slot<K>],
    values: &mut [Slot<V>],
    start: usize,
    index: usize,
    end: usize,
)
    requires { start ≤ index × index ≤ end × end < length keys.old × end < length values.old }
    ensures keeps { KeepsBefore keys.old keys.new index × KeepsBefore values.old values.new index }
    ensures keys { Lowers keys.old keys.new index end }
    ensures values { Lowers values.old values.new index end }
    ensures rest { KeepsAfter keys.old keys.new end × KeepsAfter values.old values.new end }
{
    let mut place = start;
    while place < end {
        let from = place + (index <= place) as usize;
        carry(keys, from, place, DOWN);
        carry(values, from, place, DOWN);
        place += 1;
    }
}

/// Moves one slot. A large one doesn't go through a variable, which would copy it twice.
#[inline(always)]
fn carry<T>(slots: &mut [Slot<T>], from: usize, to: usize, is_up: bool)
    requires inside { from < length slots.old × to < length slots.old }
    requires way { (is_up ≡ true → from ≤ to) × (is_up ≡ false → to ≤ from) }
    ensures gains { Gains slots.old slots.new from to 1 }
    ensures keeps {
        (i : ℕ) → IsOutside i to 1 → IsOutside i from 1
        → specs.slot.get_elem? slots.new i ≡ specs.slot.get_elem? slots.old i
    }
{
    if size_of::<T>() <= BULKY {
        let slot = take::<T, 1>(slots, from);
        return put(slots, to, slot);
    }
    if from == to {
        return;
    }
    if is_up {
        let (before, after) = slots.split_at_mut(to);
        return carry_across(before, from, after, 0);
    }
    let (before, after) = slots.split_at_mut(from);
    carry_across(after, 0, before, to);
}

/// Unlike `move_within`, it needs no code for an overlap.
#[inline(always)]
fn carry_across<T>(source: &mut [Slot<T>], from: usize, target: &mut [Slot<T>], to: usize)
    requires { from < length source.old × to < length target.old }
    ensures gains { Gains source.old target.new from to 1 }
    ensures source { KeepsBefore source.old source.new from × KeepsAfter source.old source.new from }
    ensures target { KeepsBefore target.old target.new to × KeepsAfter target.old target.new to }
{
    move_from(
        target.split_at_mut(to).1.split_at_mut(1).0,
        source.split_at_mut(from).1.split_at_mut(1).0,
    );
}

/// Moves one slot, if it is wanted. A steady move doesn't ask, so a later one overwrites it if it isn't.
#[inline(always)]
pub(super) fn bring<T>(
    slots: &mut [Slot<T>],
    from: usize,
    to: usize,
    is_wanted: bool,
    is_steady: bool,
)
    requires { to ≤ from × from < length slots.old }
    ensures gains { is_wanted ≡ true → Gains slots.old slots.new from to 1 }
    ensures keeps {
        (i : ℕ) → IsOutside i to 1 → IsOutside i from 1
        → specs.slot.get_elem? slots.new i ≡ specs.slot.get_elem? slots.old i
    }
{
    if is_steady || (is_wanted && from != to) {
        return carry(slots, from, to, DOWN);
    }
}

// ---- These stay calls, so all the columns of one type share them.

/// Rewrites a column in chunks, from its end. One that begins after the index comes from a slot earlier.
#[inline(never)]
fn raise_chunks<T>(slots: &mut [Slot<T>], index: usize)
    requires { index + 16 < length slots.old }
    ensures keeps { KeepsBefore slots.old slots.new index }
    ensures moves { Raises slots.old slots.new (index + 1) (length slots.old) }
{
    let mut place = slots.len();
    let nearest = take::<T, CHUNK>(slots, index);
    while place > CHUNK {
        place -= CHUNK;
        let chunk = take::<T, CHUNK>(slots, place - (index < place) as usize);
        put(slots, place, chunk);
    }
    put(slots, index + 1, nearest);
}

/// The same from its start. One that begins at the index or after it comes from a slot later.
#[inline(never)]
fn lower_chunks<T>(slots: &mut [Slot<T>], index: usize)
    requires { index + 16 < length slots.old }
    ensures keeps { KeepsBefore slots.old slots.new index }
    ensures moves { Lowers slots.old slots.new index (length slots.old - 1) }
{
    let end = slots.len() - 1;
    let nearest = take::<T, CHUNK>(slots, index + 1);
    let mut place = end % CHUNK;
    while place < end {
        let chunk = take::<T, CHUNK>(slots, place + (index <= place) as usize);
        put(slots, place, chunk);
        place += CHUNK;
    }
    put(slots, index, nearest);
}

// ---- A chunk moves as one value, so even a dev build knows its size.

#[inline(always)]
fn take<T, const N: usize>(slots: &mut [Slot<T>], start: usize) -> [Slot<T>; N]
    requires { start + N ≤ length slots.old }
    ensures gives { Gains slots.old result start 0 N }
    ensures keeps {
        (i : ℕ) → IsOutside i start N → specs.slot.get_elem? slots.new i ≡ specs.slot.get_elem? slots.old i
    }
{
    take_all(chunk_at_mut(slots, start))
}

#[inline(always)]
fn put<T, const N: usize>(slots: &mut [Slot<T>], start: usize, chunk: [Slot<T>; N])
    requires { start + N ≤ length slots.old }
    ensures gains { Gains chunk slots.new 0 start N }
    ensures keeps {
        (i : ℕ) → IsOutside i start N → specs.slot.get_elem? slots.new i ≡ specs.slot.get_elem? slots.old i
    }
{
    *chunk_at_mut(slots, start) = chunk;
}

/// Unlike `mem::replace`, it writes nothing.
#[inline(always)]
fn take_all<T, const N: usize>(slots: &mut [Slot<T>; N]) -> [Slot<T>; N]
    ensures { (result ≡ slots.old) × (length slots.new ≡ N) }
{
    unsafe { intrinsics::load(intrinsics::retype(slots)) }
}
