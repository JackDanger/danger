// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variables that are live here and at each label.

ghost {
  from Rattle.flat.specs.Internal.Sweeping use
    HasBit, HasFirstRow, HasRow, IsMet, IsReady, Visits, fixed_of, sizes_of, tables
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_sweeping.specs.Midway use AreSettled };
ghost { from Rattle.flat_sweeping.specs.Steps use Row, followed, forgotten, marked, saved };
ghost { from RattleLemmas.Tests use IsTrue };

use super::Sweeper;
use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;
use limits::{EXACT_SWEEPING_ROUNDS, MAX_FLAT_LIVE_WORDS, SWEEPING_ROUNDS};

/// Says whether the loops' rows have stopped growing.
pub(super) fn settle(s: &mut Sweeper, b: &Builder) -> bool
    requires rows { HasFirstRow s.old }
    requires ready { IsReady b.now s.old }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
    ensures settles {
        IsTrue result
        → (most : ℕ → Row) × AreSettled (program_of b.now) (fixed_of b.now) (tables s.new).rows most
    }
{
    // A variable gets through one more loop in each round.
    let mut left = b
        .position()
        .saturating_mul(SWEEPING_ROUNDS)
        .saturating_add(MAX_FLAT_LIVE_WORDS);
    for round in 0..b.targets.len() + 1 {
        let size = s.live.size();
        if pass(s, b) {
            return true;
        }
        let work = b
            .position()
            .saturating_add(s.live.size().saturating_sub(size));
        if work > left {
            return false;
        }
        left -= work;

        if round == EXACT_SWEEPING_ROUNDS {
            widen(s, b);
        }
        if s.live.size() > MAX_FLAT_LIVE_WORDS / 8 {
            s.live.compact();
        }
        if s.live.size() > MAX_FLAT_LIVE_WORDS / 2 {
            return false;
        }
    }
    false
}

/// Adds the row of each loop to those of the loops inside it, which is all that they can still gain. A
/// variable may then count as live for longer than it is.
fn widen(s: &mut Sweeper, b: &Builder)
    requires rows { HasFirstRow s.old }
    requires ready { IsReady b.now s.old }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
{
    let mut outer = Table::new();
    for position in 1..b.position() {
        let op = b.op(position);
        if op.kind == Kind::Loop {
            if !outer.is_empty() && s.live.size() <= MAX_FLAT_LIVE_WORDS {
                follow(s, outer.item(outer.len() - 1), false);
                follow(s, op.c, true);
                save(s, op.c);
            }
            outer.push(op.c);
        } else if op.kind == Kind::EndLoop {
            outer.pop();
        }
    }
}

/// Finds the variables that are live at each label, and says whether no loop gained one. It stops if the rows
/// don't fit.
pub(super) fn pass(s: &mut Sweeper, b: &Builder) -> bool
    requires rows { HasFirstRow s.old }
    requires ready { IsReady b.now s.old }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
    ensures settles {
        IsTrue result
        → (most : ℕ → Row) × AreSettled (program_of b.now) (fixed_of b.now) (tables s.new).rows most
    }
{
    forget(s);
    let mut has_changed = false;
    let mut depth = 0u32;
    for later in 1..b.position() {
        if s.live.size() > MAX_FLAT_LIVE_WORDS {
            return false;
        }
        let op = b.op(b.position() - later);
        has_changed |= visit(s, b, op);
        if op.kind == Kind::EndLoop {
            depth += 1;
        }
    }
    // With one loop, one pass is enough.
    !has_changed || depth == 1
}

/// Says whether a loop's row has changed.
#[inline(always)]
pub(super) fn visit(s: &mut Sweeper, b: &Builder, op: Op) -> bool
    requires rows { HasFirstRow s.old }
    requires met { IsMet b.now s.old op }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
    ensures visits { Visits (fixed_of b.now) op s.old s.new result }
{
    match op.kind {
        Kind::Get | Kind::Set => {
            let number = b.entry(op.c).number;
            if number != NONE {
                mark(s, number, op.kind == Kind::Get);
            }
        }
        Kind::Label => save(s, op.c),
        Kind::Loop => return replace(s, op.c),
        Kind::Jump | Kind::Branch => follow(s, op.c, op.kind == Kind::Branch),
        Kind::Return | Kind::Unreachable => forget(s),
        Kind::Call if op.x == FOR_GOOD => forget(s),
        _ => {}
    }
    false
}

#[inline(always)]
pub(super) fn mark(s: &mut Sweeper, number: u32, is_live: bool) -> bool
    requires rows { HasFirstRow s.old }
    requires bit { HasBit (sizes_of s.old) number }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
    ensures marks {
        (tables s.new ≡ marked (tables s.old) number is_live)
        × (result ≡ (tables s.old).live number)
    }
{
    s.live.mark(number, is_live)
}

#[inline(always)]
pub(super) fn save(s: &mut Sweeper, label: Label)
    requires rows { HasFirstRow s.old }
    requires row { HasRow (sizes_of s.old) label }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
    ensures saves { tables s.new ≡ saved (tables s.old) label }
{
    s.live.save(label);
}

/// The same. It says whether the row has changed.
fn replace(s: &mut Sweeper, label: Label) -> bool
    requires rows { HasFirstRow s.old }
    requires row { HasRow (sizes_of s.old) label }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
    ensures saves {
        (tables s.new ≡ saved (tables s.old) label)
        × (result ≡ false → (tables s.old).rows label ≡ (tables s.old).live)
    }
{
    s.live.replace(label)
}

#[inline(always)]
pub(super) fn follow(s: &mut Sweeper, label: Label, goes_on: bool)
    requires rows { HasFirstRow s.old }
    requires row { HasRow (sizes_of s.old) label }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
    ensures follows { tables s.new ≡ followed (tables s.old) label goes_on }
{
    if !goes_on {
        s.live.forget();
    }
    s.live.add(label);
}

#[inline(always)]
pub(super) fn forget(s: &mut Sweeper)
    requires { HasFirstRow s.old }
    ensures sizes { sizes_of s.new ≡ sizes_of s.old }
    ensures rest { s.new ≡ record s.old { live = s.new.live } }
    ensures forgets { tables s.new ≡ forgotten (tables s.old) }
{
    s.live.forget();
}
