// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making room in a row. A contract doesn't see a row's room, so these take its fields.
//!
//! A `try_` function that is refused memory changes nothing, and the others abort.

ghost {
  from Rattle.std.specs.Collections.Nodes.Rows use Closes, IsSized, KeepsBefore, KeepsFirst, Opens
};

use self::Spare::{Behind, HalfBefore, HalfBehind};
use super::block::Block;
use super::node::MOST;
use super::shifting::{self, is_light};
use crate::alloc::out_of_memory;
use core::mem::{self, size_of};
use core::slot::{Slot, move_from, move_within};

/// A longer row tests whether a change is at an end. In a shorter one, that branch is hard to predict.
const SHORT: usize = 8;

/// A row's first capacity. Up to this length, a change of heavy entries doesn't look for its shorter side.
const TINY: usize = 4;

/// A row's third capacity. Up to this length, a change of other entries doesn't look for its shorter side.
const SMALL: usize = 11;

/// Fewer free slots than this aren't worth moving every entry for.
const TIGHT: usize = 4;

/// Entries of more bytes than these are slow to move, or too costly to leave room for in a map of one.
const LARGE: usize = 32;
const HUGE: usize = 1024;

/// Moving one entry of more bytes than this costs as much as a branch that is guessed wrong.
const HEAVY: usize = 128;

/// Where a row that has run out of room puts its free slots.
#[derive(Clone, Copy)]
enum Spare {
    Behind,
    /// Half at each end, with an odd slot before the entries.
    HalfBefore,
    /// Half at each end, with an odd slot behind them.
    HalfBehind,
}

/// Frees the slot at the index.
#[inline(always)]
pub(super) fn try_open<K, V>(
    block: &mut Block<K, V>,
    start: &mut u16,
    capacity: &mut u16,
    shortcut: &mut u16,
    len: usize,
    index: usize,
) -> bool
    requires size { IsSized block.old start.old capacity.old × index ≤ len × len ≤ length block.old.keys }
    requires is_current { shortcut.old ≡ block.old.shortcut }
    ensures size { IsSized block.new start.new capacity.new }
    ensures room { result ≡ true → len < length block.new.keys }
    ensures keys { result ≡ true → Opens block.old.keys block.new.keys index len }
    ensures values { result ≡ true → Opens block.old.values block.new.values index len }
    ensures refused { result ≡ false → block.new ≡ block.old }
    ensures is_current { shortcut.new ≡ block.new.shortcut }
{
    if (len > SHORT || !is_light::<K, V>()) && index == len {
        return try_reserve(block, start, capacity, shortcut, len, 1);
    }
    try_shift(block, start, capacity, shortcut, len, index)
}

/// The same, by moving the entries on one side of it.
#[inline(always)]
fn try_shift<K, V>(
    block: &mut Block<K, V>,
    start: &mut u16,
    capacity: &mut u16,
    shortcut: &mut u16,
    len: usize,
    index: usize,
) -> bool
    requires size { IsSized block.old start.old capacity.old × index ≤ len × len ≤ length block.old.keys }
    requires is_current { shortcut.old ≡ block.old.shortcut }
    ensures size { IsSized block.new start.new capacity.new }
    ensures room { result ≡ true → len < length block.new.keys }
    ensures keys { result ≡ true → Opens block.old.keys block.new.keys index len }
    ensures values { result ≡ true → Opens block.old.values block.new.values index len }
    ensures refused { result ≡ false → block.new ≡ block.old }
    ensures is_current { shortcut.new ≡ block.new.shortcut }
{
    let before = *start as usize;
    let after = *capacity as usize - before - len;
    if opens_front::<K, V>(index, len, before, after) {
        if before == 0 && !try_make_room(block, start, capacity, shortcut, len, 1, HalfBefore) {
            return false;
        }
        open_front(block, start, *capacity as usize, shortcut, len, index);
        return true;
    }

    if after == 0 {
        let spare = if is_two_sided::<K, V>(len) {
            HalfBehind
        } else {
            Behind
        };
        if !try_make_room(block, start, capacity, shortcut, len, 1, spare) {
            return false;
        }
    }
    let (keys, values) = block.slots_mut_by(
        *start as usize,
        *capacity as usize,
        *shortcut as usize,
    );
    shifting::open(keys, values, index, len);
    true
}

#[inline(always)]
fn open_front<K, V>(
    block: &mut Block<K, V>,
    start: &mut u16,
    capacity: usize,
    shortcut: &mut u16,
    len: usize,
    index: usize,
)
    requires size { IsSized block.old start.old capacity × 0 < start.old × index ≤ len × len ≤ length block.old.keys }
    requires is_current { shortcut.old ≡ block.old.shortcut }
    ensures room { IsSized block.new start.new capacity × len < length block.new.keys }
    ensures keys { Opens block.old.keys block.new.keys index len }
    ensures values { Opens block.old.values block.new.values index len }
    ensures is_current { shortcut.new ≡ block.new.shortcut }
{
    *start -= 1;
    block.move_start(*start as usize + 1, *start as usize);
    *shortcut = block.shortcut(*start as usize, capacity) as u16;
    let (keys, values) = block.slots_mut_by(*start as usize, capacity, *shortcut as usize);
    shifting::lower(keys, values, 0, 0, index);
}

/// Fills the slot at the index, by moving the entries on one side of it.
#[inline]
pub(super) fn close<K, V>(
    block: &mut Block<K, V>,
    start: &mut u16,
    capacity: usize,
    shortcut: &mut u16,
    last: usize,
    index: usize,
)
    requires size { IsSized block.old start.old capacity × capacity < 2 ^ 16 }
    requires inside { index ≤ last × last < length block.old.keys }
    requires is_current { shortcut.old ≡ block.old.shortcut }
    ensures room { IsSized block.new start.new capacity × last ≤ length block.new.keys }
    ensures keys { Closes block.old.keys block.new.keys index last }
    ensures values { Closes block.old.values block.new.values index last }
    ensures is_current { shortcut.new ≡ block.new.shortcut }
{
    let before = *start as usize;
    let (keys, values) = block.slots_mut_by(before, capacity, *shortcut as usize);
    if !is_near_front::<K, V>(index, last + 1) {
        return shifting::close(keys, values, index, last);
    }
    shifting::raise(keys, values, 0, 0, index);
    block.move_start(before, before + 1);
    *start += 1;
    *shortcut = block.shortcut(before + 1, capacity) as u16;
}

#[inline(always)]
fn is_heavy<K, V>() -> bool {
    size_of::<(K, V)>() > HEAVY
}

/// Whether a change moves the entries on its shorter side. If they are light or few, choosing costs more than it saves.
#[inline(always)]
fn is_two_sided<K, V>(len: usize) -> bool {
    if is_heavy::<K, V>() {
        return len > TINY;
    }
    !is_light::<K, V>() && len > SMALL
}

#[inline(always)]
fn is_near_front<K, V>(index: usize, len: usize) -> bool {
    if is_two_sided::<K, V>(len) {
        return index < len / 2;
    }
    len > SHORT && index == 0
}

/// Whether an insertion moves the entries before it, given the free slots at each end. A row with few of those uses
/// the end that has more. Heavy entries keep to the shorter side until its end is full.
#[inline(always)]
fn opens_front<K, V>(index: usize, len: usize, before: usize, after: usize) -> bool {
    if is_heavy::<K, V>() {
        // A new first key of a long row is often followed by more, so it makes room at the front.
        if before.wrapping_add(after) < TIGHT
            && (before == 0) != (after == 0)
            && (index > 0 || len <= SMALL)
        {
            return after == 0;
        }
        return is_near_front::<K, V>(index, len.wrapping_add(1));
    }
    if is_two_sided::<K, V>(len)
        && before.wrapping_add(after) < TIGHT
        && before != after
        && index > 0
    {
        return before > after;
    }
    is_near_front::<K, V>(index, len)
}

/// Makes room for so many more entries at the end.
#[inline(always)]
pub(super) fn reserve<K, V>(
    block: &mut Block<K, V>,
    start: &mut u16,
    capacity: &mut u16,
    shortcut: &mut u16,
    len: usize,
    more: usize,
)
    requires size { IsSized block.old start.old capacity.old × len ≤ length block.old.keys × more < 2 ^ 16 }
    requires is_current { shortcut.old ≡ block.old.shortcut }
    ensures room { IsSized block.new start.new capacity.new × len + more ≤ length block.new.keys }
    ensures keeps { KeepsFirst block.old block.new len }
    ensures is_current { shortcut.new ≡ block.new.shortcut }
{
    if !try_reserve(block, start, capacity, shortcut, len, more) {
        out_of_memory();
    }
}

#[inline(always)]
fn try_reserve<K, V>(
    block: &mut Block<K, V>,
    start: &mut u16,
    capacity: &mut u16,
    shortcut: &mut u16,
    len: usize,
    more: usize,
) -> bool
    requires size { IsSized block.old start.old capacity.old × len ≤ length block.old.keys × more < 2 ^ 16 }
    requires is_current { shortcut.old ≡ block.old.shortcut }
    ensures size { IsSized block.new start.new capacity.new }
    ensures room { result ≡ true → len + more ≤ length block.new.keys }
    ensures keeps { KeepsFirst block.old block.new len }
    ensures refused { result ≡ false → block.new ≡ block.old }
    ensures is_current { shortcut.new ≡ block.new.shortcut }
{
    if *start as usize + len + more <= *capacity as usize {
        return true;
    }
    try_make_room(block, start, capacity, shortcut, len, more, Behind)
}

/// Moves the entries, to a larger block if need be.
#[inline(never)]
fn try_make_room<K, V>(
    block: &mut Block<K, V>,
    start: &mut u16,
    capacity: &mut u16,
    shortcut: &mut u16,
    len: usize,
    more: usize,
    spare: Spare,
) -> bool
    requires size { IsSized block.old start.old capacity.old × len ≤ length block.old.keys × more < 2 ^ 16 }
    requires is_current { shortcut.old ≡ block.old.shortcut }
    ensures size { IsSized block.new start.new capacity.new × len ≤ length block.new.keys }
    ensures behind { result ≡ true → spare ≡ types.Behind → len + more ≤ length block.new.keys }
    ensures front { result ≡ true → spare ≡ types.HalfBefore → 0 < more → 0 < start.new }
    ensures back { result ≡ true → spare ≡ types.HalfBehind → 0 < more → len < length block.new.keys }
    ensures keeps { KeepsFirst block.old block.new len }
    ensures refused { result ≡ false → block.new ≡ block.old }
    ensures is_current { shortcut.new ≡ block.new.shortcut }
{
    let size = size_of::<(K, V)>();
    if let (0, 1, Behind) = (*capacity, more, spare) {
        // Many maps get no further than this, and a constant size is faster to allocate.
        let least = step_for(1, size);
        let (first, has_room) = Block::try_new(least);
        if has_room {
            *block = first;
            *capacity = least as u16;
            *shortcut = block.shortcut(0, least) as u16;
        }
        return has_room;
    }

    let wanted = capacity_for(len + more, *capacity, size);
    let to = match spare {
        Behind => 0,
        HalfBefore => (wanted - len + 1) / 2,
        HalfBehind => (wanted - len) / 2,
    };
    if !relocate(block, *start as usize, *capacity as usize, to, wanted, len) {
        return false;
    }
    *start = to as u16;
    *capacity = wanted as u16;
    *shortcut = block.shortcut(to, wanted) as u16;
    true
}

/// Moves the entries and their start, to a new block if it has to have another capacity. No node is anywhere near
/// too large for a `u16`.
#[inline(always)]
fn relocate<K, V>(
    block: &mut Block<K, V>,
    from: usize,
    capacity: usize,
    to: usize,
    wanted: usize,
    len: usize,
) -> bool
    requires { IsSized block.old from capacity × from + len ≤ capacity × to + len ≤ wanted × capacity < 2 ^ 16 }
    ensures size { result ≡ true → IsSized block.new to wanted × wanted < 2 ^ 16 }
    ensures keeps { KeepsFirst block.old block.new len }
    ensures refused { result ≡ false → block.new ≡ block.old }
{
    if wanted == capacity {
        slide(block, from, to, capacity, len);
        return true;
    }
    if wanted > u16::MAX as usize {
        return false;
    }
    let (larger, has_room) = Block::try_new(wanted);
    if !has_room {
        return false;
    }

    let mut old = mem::replace(block, larger);
    block.move_start(0, to);
    if len > 0 {
        let (old_keys, old_values) = old.slots_mut(from, capacity);
        let (keys, values) = block.slots_mut(to, wanted);
        transfer(old_keys, 0, keys, 0, len);
        transfer(old_values, 0, values, 0, len);
    }
    old.free(from, capacity);
    true
}

#[inline(always)]
fn slide<K, V>(block: &mut Block<K, V>, from: usize, to: usize, capacity: usize, len: usize)
    requires { IsSized block.old from capacity × from + len ≤ capacity × to + len ≤ capacity }
    ensures size { IsSized block.new to capacity }
    ensures keeps { KeepsFirst block.old block.new len }
{
    block.move_start(from, 0);
    let (keys, values) = block.slots_mut(0, capacity);
    slide_column(keys, from, to, len);
    slide_column(values, from, to, len);
    block.move_start(0, to);
}

// ---- A move of any length takes much code, so all the columns of one type share these.

#[inline(never)]
fn slide_column<T>(slots: &mut [Slot<T>], from: usize, to: usize, count: usize)
    requires { from + count ≤ length slots.old × to + count ≤ length slots.old }
    ensures gains { specs.slot.Gains slots.old slots.new from to count }
{
    move_within(slots, from, to, count);
}

#[inline(never)]
fn move_column<T>(target: &mut [Slot<T>], source: &mut [Slot<T>])
    requires { length target.old ≡ length source.old }
    ensures gains { target.new ≡ source.old }
    ensures empties { source.new ≡ specs.slot.vacant (length source.old) }
{
    move_from(target, source);
}

#[inline(always)]
pub(super) fn transfer<T>(
    source: &mut [Slot<T>],
    from: usize,
    target: &mut [Slot<T>],
    to: usize,
    count: usize,
)
    requires { from + count ≤ length source.old × to + count ≤ length target.old }
    ensures gains { specs.slot.Gains source.old target.new from to count }
    ensures keeps { KeepsBefore source.old source.new from × KeepsBefore target.old target.new to }
{
    move_column(
        target.split_at_mut(to).1.split_at_mut(count).0,
        source.split_at_mut(from).1.split_at_mut(count).0,
    );
}

// ---- Capacities

/// The capacity to give a row that has run out of room at one end.
#[inline]
fn capacity_for(mut needed: usize, capacity: u16, size: usize) -> usize
    requires { needed < 2 ^ 20 }
    ensures { needed ≤ result × result < 2 ^ 21 }
{
    let slots = capacity as usize;
    if needed <= slots {
        // A queue that nearly fills its row would move all of it at each step. So it grows, if a node has use for that.
        if slots + 1 >= needed + TIGHT || needed <= SMALL || slots > MOST {
            return slots;
        }
        needed = slots + 1;
    }
    step_for(needed, size)
}

/// The least capacity that a row grows through, and that has this much room.
///
/// Growing moves every entry, so entries of a larger `size` take fewer steps.
#[inline]
pub(super) fn step_for(needed: usize, size: usize) -> usize
    requires { 0 < needed × needed < 2 ^ 20 }
    ensures { needed ≤ result }
    ensures near { result < needed + 32 }
{
    match needed {
        1 if size > HUGE => 1,
        ..=TINY => TINY,
        ..=8 => 8,
        ..=SMALL => SMALL,
        ..=24 if size > LARGE => 24,
        ..=40 if size > LARGE => 40,
        ..=MOST if size > LARGE => MOST + 1,
        _ => rounded(needed, 16),
    }
}

/// The next multiple of a power of two.
#[inline(always)]
pub(super) fn rounded(count: usize, unit: usize) -> usize
    requires { 0 < count × count < 2 ^ 20 × 0 < unit × unit < 2 ^ 20 }
    ensures { count ≤ result × result < count + unit }
{
    count + (unit - 1 - (count - 1) % unit)
}

/// No node is anywhere near too large for this.
#[inline(always)]
pub(super) fn checked(capacity: usize) -> u16
    ensures { result ≡ capacity }
{
    if capacity > u16::MAX as usize {
        out_of_memory();
    }
    capacity as u16
}
