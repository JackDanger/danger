// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a wide loop may gain, and from how many turns.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.vector.specs.Turns.Apart use LoadsFirst };
ghost { from Rattle.vector.specs.View use InTable };

use crate::ranges::access;
use crate::turn::Turn;
use crate::wide::laps::joins_tests;
use crate::{Plan, hold, turn};
use expand::turns::fills;
use ids::Label;
use machine::{FloatUn, Size, Width};
use mid::{BinOp, Cond, FloatOp, Func, Inst};
use mid_func::operand::{is_imm, same_start};

/// A rising copy or fill of fewer wide turns is left to `expand`, which does most short ones
/// better.
const MIN_MOVE_TURNS: u64 = 4;

/// Lanes compare words with a sign. Joining the registers that pick words without one costs about
/// as much as this many wide turns save.
const MIN_PICK_TURNS: u64 = 4;

/// A loop that laps takes shorter runs.
const MIN_LONG_TURNS: u64 = 4;

/// A copy that holds cells needs a store.
pub fn may_gain(f: &Func, t: &Turn, holds: bool) -> bool
    requires { InTable f.now t.now }
{
    if holds {
        hold::has_store(f, t)
    } else {
        turn::is_plain(f, t) && !only_multiplies(f, t)
    }
}

/// Whether the turn has no access and several products of words. Lanes build each from three.
fn only_multiplies(f: &Func, t: &Turn) -> bool
    requires { InTable f.now t.now }
{
    let mut products = 0u32;
    for row in 0..t.len() {
        match t.row(f, row) {
            Inst::Load { .. } | Inst::Store { .. } => return false,
            Inst::Bin {
                op: BinOp::Mul,
                s: Size::S64,
                ..
            } => products = products.saturating_add(1),
            _ => {}
        }
    }
    products > 1
}

const LONG_ITEM: u64 = 32;

const PAIR: u64 = 16;

/// Whether lanes pay for words that are gathered from longer items: all lanes are words, and the
/// turn works on floats, adds to a sum or works out whole items.
pub fn pays_gathers(f: &Func, t: &Turn, p: &Plan) -> bool
    requires { InTable f.now t.now }
{
    let mut works = p.roles.nsums > 0;
    let (mut stored, mut worked) = (0u64, 0u64);
    for row in 0..t.len() {
        works |= matches!(t.row(f, row), Inst::FloatBin { .. } | Inst::Lanes { .. });
        match t.row(f, row) {
            Inst::Store { .. } => stored = stored.saturating_add(8),
            Inst::Bin { rhs, .. } if !is_imm(rhs) => worked = worked.saturating_add(8),
            _ => {}
        }
    }
    // Such a turn fills vector registers by itself.
    if stored >= LONG_ITEM && loads_first(f, t) {
        return false;
    }
    let ranges = p.ranges.all.iter().take(p.ranges.len);
    works |= stored > 8
        && worked >= stored
        && ranges.filter(|r| r.stores).all(|r| r.stride == stored);
    // Pairs of words that are turned round, or made of one list's words.
    let mut all = p.ranges.all.iter().take(p.ranges.len);
    let fits = all.all(|r| r.stride == PAIR || (!r.stores && r.stride < PAIR));
    works |= stored == PAIR && p.ranges.len <= 2 && fits;
    (works && p.widths.narrowest == Width::W64) || is_slow(f, t, p)
}

/// Whether the turn divides `f32` or takes their roots, which pays for bringing them together, and
/// stores to no long item.
fn is_slow(f: &Func, t: &Turn, p: &Plan) -> bool
    requires { InTable f.now t.now }
{
    let mut slow = false;
    for row in 0..t.len() {
        slow |= match t.row(f, row) {
            Inst::FloatBin { op, .. } =>
                matches!(op, FloatOp::Div | FloatOp::Of { op: FloatUn::Sqrt }),
            _ => false,
        };
    }
    let mut all = p.ranges.all.iter().take(p.ranges.len);
    slow && p.widths.narrowest == Width::W32 && all.all(|r| !r.stores || r.stride <= 8)
}

/// Whether two accesses go through one base and index, so that their ranges are likely to meet.
fn shifts(f: &Func, t: &Turn) -> bool
    requires { InTable f.now t.now }
{
    for row in 0..t.len() {
        for other in 0..row {
            if let Some(a) = access(t.row(f, row)) {
                if let Some(b) = access(t.row(f, other)) {
                    if same_start(a.addr, b.addr) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Whether the turn has one store, and loads too or stores a byte, carries its counter alone and
/// has no two accesses through one base and index. With no line on lanes that is a copy or a fill,
/// which `expand` mostly does better where it is short.
pub fn moves_once(f: &Func, t: &Turn) -> bool
    requires { InTable f.now t.now }
{
    let mut stores = 0;
    let mut carried = 0;
    let mut is_move = false;
    for row in 0..t.len() {
        if t.carried(f, row).is_some() {
            carried += 1;
        }
        if let Some(a) = access(t.row(f, row)) {
            stores += a.stores as u32;
            is_move |= !a.stores || a.w == Width::W8;
        }
    }
    stores == 1 && is_move && carried == 1 && !shifts(f, t)
}

/// Whether `expand` takes the loop: it only fills. A round for loops that lap leaves all others.
pub fn is_left(f: &Func, head: Label, laps: bool) -> bool
    requires { Sized f.now × Shaped f.now × (head.id < f.now.nblocks) }
{
    if laps {
        return !joins_tests(f, head.id as usize);
    }
    fills(f, head)
}

/// The fewest wide turns for which the wide loop runs.
pub fn least_wide_turns(
    works: bool,
    long: bool,
    order_of_words: Option<Cond>,
    f: &Func,
    t: &Turn,
    way: u64,
) -> u64
    requires { InTable f.now t.now }
    ensures { (1 ≤ result) × (result ≤ 4) }
{
    if let Some(Cond::Ult | Cond::Ule | Cond::Ugt | Cond::Uge) = order_of_words {
        MIN_PICK_TURNS
    } else if long {
        MIN_LONG_TURNS
    } else if works || way != 1 || !moves_once(f, t) {
        1
    } else {
        MIN_MOVE_TURNS
    }
}

/// Whether no load of the turn comes after a store.
pub fn loads_first(f: &Func, t: &Turn) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → LoadsFirst f.now t.now }
{
    let mut stored = false;
    for row in 0..t.len() {
        if let Some(a) = access(t.row(f, row)) {
            if a.stores {
                stored = true;
            } else if stored {
                return false;
            }
        }
    }
    true
}
