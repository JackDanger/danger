// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A greatest or least value that a loop carries, and that takes an item only under a test. The
//! test picks the item or a number that changes nothing, so the turn waits for one select.

ghost { from Rattle.simplify.specs.Rules.Nested use ExtremeOf, IdleFor, SidedAs };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };

use crate::values::eval::{negated, swapped};
use crate::walk::lanes::beside;
use crate::walk::lanes::chained::is_carried;
use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use machine::Width;
use mid::{BLOCKS, Cond, Inst, Operand, Test};
use mid_func::operand::{reg, same};
use support::word;

/// `part` where it stands in this order to the value kept, and else that value.
#[derive(Clone, Copy)]
pub struct Extreme {
    pub order: Cond,
    pub w: Width,
    pub part: Operand,
}

/// How many rows of the block are read for other readers.
const MAX_ROWS: u32 = 64;

fn reads(inst: Inst, word: Operand) -> bool {
    match inst {
        Inst::Select {
            test: Test::Int { lhs, rhs, .. },
            yes,
            no,
            ..
        } => same(lhs, word) || same(rhs, word) || same(yes, word) || same(no, word),
        Inst::Bin { lhs, rhs, .. } => same(lhs, word) || same(rhs, word),
        Inst::Move { src, .. } | Inst::Store { src, .. } => same(src, word),
        Inst::Zext { src, .. } => same(reg(src), word),
        _ => false,
    }
}

/// Whether one row of a short block reads the word. With another reader the select would stay.
fn is_read_once(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now }
{
    let rows = w.f.blocks[w.block.id as usize % BLOCKS].insts;
    let mut count: u32 = 0;
    for k in 0..MAX_ROWS {
        if k < rows.len {
            let inst = beside::row(w.f, rows.first as u64 + k as u64);
            count = count.saturating_add(reads(inst, word) as u32);
        }
    }
    count == 1 && rows.len <= MAX_ROWS
}

/// For a select of this block between `kept` and another value, by a test of the two.
pub fn extreme(w: &Walk, made: Operand, kept: Operand) -> Option<Extreme>
    requires { WalkOk w.now × Live (out_of w.now) made × Live (out_of w.now) kept }
    ensures { ExtremeOf w.now made kept result }
{
    let Inst::Select {
        test: Test::Int {
            cond,
            w: width,
            lhs,
            rhs,
        },
        yes,
        no,
        ..
    } = def(w.out, &w.t.values, made)
    else {
        return None;
    };
    if !w.t.values.known_of(kept).fits(width) {
        return None;
    }
    if !is_carried(w, kept) || !is_read_once(w, made) {
        return None;
    }
    if same(rhs, kept) {
        return sided(cond, width, lhs, yes, no, kept);
    }
    if same(lhs, kept) {
        return sided(swapped(cond), width, rhs, yes, no, kept);
    }
    None
}

fn sided(
    order: Cond,
    w: Width,
    part: Operand,
    yes: Operand,
    no: Operand,
    kept: Operand,
) -> Option<Extreme>
    ensures { SidedAs order w part yes no kept result }
{
    if same(yes, part) && same(no, kept) {
        return Some(Extreme { order, w, part });
    }
    if same(no, part) && same(yes, kept) {
        let order = negated(order);
        return Some(Extreme { order, w, part });
    }
    None
}

/// The number that takes the place of no other in this order.
pub fn idle(order: Cond, w: Width) -> Option<u64>
    ensures { IdleFor order w result }
{
    let most = word::mask(w);
    match order {
        Cond::Eq | Cond::Ne => None,
        Cond::Ugt | Cond::Uge => Some(0),
        Cond::Ult | Cond::Ule => Some(most),
        Cond::Sgt | Cond::Sge => Some(most / 2 + 1),
        Cond::Slt | Cond::Sle => Some(most / 2),
    }
}
