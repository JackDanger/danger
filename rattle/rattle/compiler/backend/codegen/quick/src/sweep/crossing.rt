// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variables that live across a call. The others may have registers that calls overwrite.

ghost { from Rattle.flat.specs.Internal.Sweeping use HasCrossed, tables };
ghost { from Rattle.flat.specs.Internal.Writing.Scan use Passes, positions };
ghost { from Rattle.flat.specs.Sets use has_bit, live_in };
ghost { from Rattle.flat.specs.Swept use AreDescending };

use super::Sweeper;
use crate::table::Table;
use flat_ir::*;

#[inline(always)]
#[total]
pub(super) fn has(crossed: &Table<u64>, number: u32) -> bool
    ensures { result ≡ live_in crossed.now number }
{
    crossed.item_if_any(number / 64, 0) >> (number % 64) & 1 == 1
}

/// Marks those that are live after the call.
pub(super) fn by_variables(s: &mut Sweeper)
    ensures rest { s.new ≡ record s.old { crossed = s.new.crossed } }
    ensures marks { live_in s.new.crossed ≡ λ n. live_in s.old.crossed n || (tables s.old).live n }
{
    for index in 0..s.live.marked() {
        let (word, bits) = s.live.marked_word(index);
        include(&mut s.crossed, word, bits);
    }
}

/// Marks those in whose place a value lives across a call.
pub(super) fn by_values(s: &mut Sweeper, count: u32)
    requires { count ≤ length s.old.lives }
    ensures crosses { AreDescending (positions s.old.calls) → HasCrossed s.old s.new count count }
    ensures rest { s.new ≡ record s.old { crossed = s.new.crossed } }
{
    let mut left = s.calls.len();
    for position in 0..count {
        let life = s.lives.item(position);
        if life.shared >= count && next_call(&s.calls, &mut left, position) < life.end {
            mark(&mut s.crossed, life.shared - count);
        }
    }
}

/// The first call after this position, or `NONE`.
#[inline(always)]
fn next_call(calls: &Table<(u32, u32)>, left: &mut u32, position: u32) -> u32
    requires { left.old ≤ length calls.now }
    ensures fewer { left.new ≤ left.old }
    ensures passes { Passes (positions calls.now) left.old left.new position result }
{
    while *left > 0 {
        let call = calls.item(*left - 1).0;
        if call > position {
            return call;
        }
        *left -= 1;
    }
    NONE
}

#[inline(always)]
fn mark(crossed: &mut Table<u64>, number: u32)
    ensures has { live_in crossed.new number ≡ true }
    ensures more {
        (other : ℕ) → live_in crossed.old other ≡ true → live_in crossed.new other ≡ true
    }
{
    include(crossed, number / 64, 1 << (number % 64));
}

#[inline(always)]
fn include(crossed: &mut Table<u64>, word: u32, bits: u64)
    requires { word < 2 ^ 31 }
    ensures {
        (number : ℕ)
        → live_in crossed.new number
          ≡ (live_in crossed.old number || eqb word (number / 64) && has_bit bits number)
    }
{
    crossed.grow(word + 1, 0);
    let old = crossed.item(word);
    crossed.put(word, old | bits);
}
