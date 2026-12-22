// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How long values and variables live.

ghost {
  from Rattle.flat.specs.Internal.Sweeping use HasFirstRow, HasLives, extents, sizes_of, tables
};
ghost { from Rattle.flat_ir.specs.Meaning use changed };
ghost { from Rattle.flat_sweeping.specs.Steps use needed_until, reaching, reaching_if, stretched };
ghost { from RattleLemmas.Tests use IsTrue };

use super::{Assigned, Life, Sweeper};
use flat_ir::*;

/// Makes every live variable's life reach a position.
pub(super) fn stretch(s: &mut Sweeper, count: u32, position: u32)
    requires rows { HasFirstRow s.old }
    requires lives { HasLives (sizes_of s.old) count × (position < 2 ^ 31) }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures stretches { tables s.new ≡ stretched count position (tables s.old) }
{
    for index in 0..s.live.marked() {
        let (word, mut left) = s.live.marked_word(index);
        while left != 0 {
            let number = word * 64 + left.trailing_zeros();
            left &= left - 1;
            start_at(s, number, position);
            reach(s, count + number, position + 1, 0);
        }
    }
}

/// Makes a life last until a position, and weigh more.
#[inline(always)]
pub(super) fn reach(s: &mut Sweeper, index: u32, position: u32, weight: u32)
    requires { index < length s.old.lives }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { lives = s.new.lives } }
    ensures reaches {
        tables s.new ≡ record (tables s.old) { end = reaching (tables s.old).end index position }
    }
{
    let life = s.lives.item_mut(index);
    life.end = life.end.max(position);
    // A weight only ranks lives, so it may wrap.
    life.weight = life.weight.wrapping_add(weight);
}

#[inline(always)]
pub(super) fn end_at(s: &mut Sweeper, index: u32, position: u32)
    requires { index < length s.old.lives }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures ends {
        tables s.new ≡ record (tables s.old) { end = changed (tables s.old).end index position }
    }
{
    s.lives.item_mut(index).end = position;
}

#[inline(always)]
pub(super) fn share(s: &mut Sweeper, value: Value, index: u32)
    requires { value < length s.old.lives }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures shares {
        tables s.new ≡ record (tables s.old) { shared = changed (tables s.old).shared value index }
    }
{
    s.lives.item_mut(value).shared = index;
}

#[inline(always)]
pub(super) fn prefer(s: &mut Sweeper, index: u32, register: u8)
    requires { index < length s.old.lives }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures prefers {
        tables s.new
        ≡ record (tables s.old) { register = changed (tables s.old).register index register }
    }
{
    s.lives.item_mut(index).register = register;
}

#[inline(always)]
pub(super) fn pair(s: &mut Sweeper, index: u32, partner: u32)
    requires rows { HasFirstRow s.old }
    requires lives { (index < length s.old.lives) × (partner < length s.old.lives) }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures same { tables s.new ≡ tables s.old }
{
    s.lives.item_mut(index).partner = partner;
}

/// A value from before a loop has to last for all of it.
#[inline(always)]
pub(super) fn needed_until(s: &Sweeper, value: Value, position: u32) -> u32
    ensures { result ≡ needed_until (extents s.now.loops) value position }
{
    for index in 0..s.loops.len() {
        let open = s.loops.item(index);
        if open.start > value {
            return position.max(open.end);
        }
    }
    position
}

#[inline(always)]
pub(super) fn read_if(s: &mut Sweeper, is_read: bool, value: Value, position: u32)
    requires { IsTrue is_read → value < length s.old.lives }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures reads {
        let old = tables s.old in
        tables s.new ≡ record old {
          end = reaching_if is_read old.end value (needed_until old.loops value position);
        }
    }
{
    if is_read {
        reach(s, value, needed_until(s, value, position), s.weight);
    }
}

#[inline(always)]
pub(super) fn put_in_place(s: &mut Sweeper, count: u32, value: Value, index: u32, life: Life)
    requires value { value < length s.old.lives }
    requires lives { HasLives (sizes_of s.old) count }
    requires index { (count ≤ index) × (index < length s.old.lives) }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures puts {
        let old = tables s.old in
        tables s.new ≡ record old {
          end = reaching old.end index life.end;
          shared = changed old.shared value index;
          start = changed old.start (index - count) value;
          next_set = changed old.next_set (index - count) value;
        }
    }
{
    share(s, value, index);
    start_at(s, index - count, value);
    write_at(s, index - count, value);
    reach(s, index, life.end, life.weight.wrapping_sub(s.weight));
}

#[inline(always)]
pub(super) fn assign(s: &mut Sweeper, number: u32, start: u32, next_set: u32, is_float: bool)
    requires { number < length s.old.assigned }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures assigns {
        let old = tables s.old in
        tables s.new ≡ record old {
          start = changed old.start number start;
          next_set = changed old.next_set number next_set;
          is_float = changed old.is_float number is_float;
        }
    }
{
    s.assigned.put(
        number,
        Assigned {
            start,
            next_set,
            is_float,
        },
    );
}

#[inline(always)]
pub(super) fn start_at(s: &mut Sweeper, number: u32, position: u32)
    requires { number < length s.old.assigned }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { assigned = s.new.assigned } }
    ensures starts {
        tables s.new
        ≡ record (tables s.old) { start = changed (tables s.old).start number position }
    }
{
    s.assigned.item_mut(number).start = position;
}

#[inline(always)]
fn write_at(s: &mut Sweeper, number: u32, position: u32)
    requires { number < length s.old.assigned }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { assigned = s.new.assigned } }
    ensures writes {
        tables s.new
        ≡ record (tables s.old) { next_set = changed (tables s.old).next_set number position }
    }
{
    s.assigned.item_mut(number).next_set = position;
}
