// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which lives get the registers that calls keep. The scan meets lives in the order in which they
//! start, so this ranks all that cross a call first. Any advice is right.

ghost { from Rattle.flat.specs.Internal.Writing.Ranking use AreRanked };

use crate::allocate::{KEPT_WORDS, is_last};
use crate::builder::Builder;
use crate::sweep::{Life, Sweeper};
use crate::table::Table;
use flat_ir::*;

/// It has to do without one.
const NOT_KEPT: u8 = 32;

const NO_ADVICE: u8 = 33;

/// A life that is used no more often than this doesn't pay for saving a register.
const LIGHT: u32 = 2;

/// Each register that calls keep, as a set.
const KEPT: [u32; 4] = [1 << 3, 1 << 5, 1 << 12, 1 << 13];

/// A bit for each stretch.
type Stretches = [u64; 4];

#[derive(Drop)]
pub struct Advice {
    /// For each life, or empty.
    registers: Table<u8>,
    /// The positions of those that come back, last first.
    calls: Table<u32>,
    /// Each has its rank, whether it is light, its first and last stretch, and its number.
    ranked: Table<u64>,
}

impl Advice {
    pub fn new() -> Advice {
        Advice {
            registers: Table::new(),
            calls: Table::new(),
            ranked: Table::new(),
        }
    }

    /// The registers that a life may have, of those that calls keep.
    #[inline(always)]
    #[total]
    pub fn allowed(&self, index: u32, busy: u32) -> u32 {
        match self.registers.item_if_any(index, NO_ADVICE) {
            NOT_KEPT => 0,
            own if own < NOT_KEPT && !has(busy, own as u32) => bit(own as u32),
            _ => u32::MAX,
        }
    }

    #[total]
    pub fn give(&mut self, b: &Builder, s: &Sweeper)
        requires { length s.now.lives ≡ length b.now.ops + length s.now.assigned }
    {
        self.registers.clear();
        if s.calls.is_empty() {
            return;
        }
        // There are at most 256 stretches.
        let shift = 24u32.saturating_sub(b.ops.len().leading_zeros());
        self.ranked.clear();
        self.calls.clear();
        self.rank_values(b, s, shift);
        self.rank_variables(b.ops.len(), s, shift);
        if self.ranked.len() > 1 {
            self.ranked.sort_descending();
        }
        self.registers.fill(s.lives.len(), NO_ADVICE);
        share_out(&self.ranked, &mut self.registers);
    }

    #[total]
    fn rank_values(&mut self, b: &Builder, s: &Sweeper, shift: u32)
        requires lives { length b.now.ops ≤ length s.now.lives }
        requires ranked { AreRanked self.old.ranked (length s.now.lives) }
        ensures { AreRanked self.new.ranked (length s.now.lives) }
    {
        let count = b.ops.len();
        let mut call = NONE;
        for later in 0..count {
            let position = count - 1 - later;
            let (op, life) = (b.ops.item(position), s.lives.item(position));
            if call < life.end && needs_word(op, life) {
                self.ranked.push(entry(life, position, position, shift));
            }
            if op.kind == Kind::Call && op.x != FOR_GOOD && !is_last(b, position) {
                call = position;
                self.calls.push(call);
            }
        }
    }

    #[total]
    fn rank_variables(&mut self, count: u32, s: &Sweeper, shift: u32)
        requires lives { length s.now.lives ≡ count + length s.now.assigned }
        requires ranked { AreRanked self.old.ranked (length s.now.lives) }
        ensures { AreRanked self.new.ranked (length s.now.lives) }
    {
        for number in 0..s.assigned.len() {
            let (it, index) = (s.assigned.item(number), s.lives.after(count, number));
            let life = s.lives.item(index);
            if !it.is_float && s.may_cross(index) && self.call_after(it.start) < life.end {
                self.ranked.push(entry(life, index, it.start, shift));
            }
        }
    }

    /// The first one, or `NONE`.
    #[total]
    fn call_after(&self, position: u32) -> u32 {
        // How many come after the position.
        let mut later = 0u32;
        for step in self.calls.len().leading_zeros()..32 {
            let more = later | 0x8000_0000 >> (step % 32);
            if self.calls.item_if_any(more.wrapping_sub(1), 0) > position {
                later = more;
            }
        }
        self.calls.item_if_any(later.wrapping_sub(1), NONE)
    }
}

#[total]
fn share_out(ranked: &Table<u64>, registers: &mut Table<u8>)
    requires { AreRanked ranked.now (length registers.old) }
{
    let (mut taken, mut used) = ([[0u64; 4]; 4], 0);
    for place in 0..ranked.len() {
        let it = ranked.item(place);
        let wanted = between(byte(low(it >> 40)), byte(low(it >> 32)));
        let mut free = if it >> 48 & 1 == 0 { KEPT_WORDS } else { used };
        for index in 0..4 {
            if meet(taken[index], wanted) {
                free &= !KEPT[index];
            }
        }
        let own = choose(free, used);
        for index in 0..4 {
            if own == KEPT[index] {
                taken[index] = joined(taken[index], wanted);
            }
        }
        used |= own;
        registers.put(low(it), byte(own.trailing_zeros()));
    }
}

#[inline(always)]
#[total]
fn between(first: u8, last: u8) -> Stretches {
    let (start, end) = (first as u32, last as u32 + 1);
    [
        below(end, 0) & !below(start, 0),
        below(end, 64) & !below(start, 64),
        below(end, 128) & !below(start, 128),
        below(end, 192) & !below(start, 192),
    ]
}

/// Of the 64 stretches from `first` on.
#[inline(always)]
#[total]
fn below(end: u32, first: u32) -> u64 {
    let count = end.saturating_sub(first);
    if count < 64 {
        !(u64::MAX << count)
    } else {
        u64::MAX
    }
}

#[inline(always)]
#[total]
fn meet(a: Stretches, b: Stretches) -> bool {
    a[0] & b[0] | a[1] & b[1] | a[2] & b[2] | a[3] & b[3] != 0
}

#[inline(always)]
#[total]
fn joined(a: Stretches, b: Stretches) -> Stretches {
    [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]]
}

#[inline(always)]
#[total]
fn needs_word(op: Op, life: Life) -> bool {
    let gives_value = (op.kind as u8) < Kind::Store as u8 || op.kind == Kind::Atomic;
    gives_value && op.kind as u8 >= Kind::Symbol as u8 && life.shared == 0 && op.class != FLOAT
}

/// A life ranks by its weight over about the root of its length.
#[total]
fn entry(life: Life, index: u32, start: u32, shift: u32) -> u64
    ensures { result % 2 ^ 32 ≡ index }
{
    let length = life.end.wrapping_sub(start) | 8;
    let worth = (life.weight as u64) << 16 >> ((32 - length.leading_zeros()) / 2) | 1;
    let zeros = worth.leading_zeros() % 64;
    let rank = (63 - zeros as u64) << 9 | worth << zeros >> 54 & 0x1FF;
    let first = byte(start >> (shift % 32)) as u64;
    let last = byte(life.end.wrapping_sub(1) >> (shift % 32)) as u64;
    rank << 49 | ((life.weight <= LIGHT) as u64) << 48 | first << 40 | last << 32 | index as u64
}

/// One of the free registers as a set, best one that is saved anyway.
#[inline(always)]
#[total]
fn choose(free: u32, used: u32) -> u32 {
    let best = if free & used != 0 { free & used } else { free };
    best & best.wrapping_neg()
}
