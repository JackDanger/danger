// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two branches in a row on the order of one pair, as a comparison of the first keys leaves,
//! where the code for a tie can't run early. A test for the tie goes first. It is the better
//! predicted, and the order that is left picks between two short arms, which can be flattened. A
//! row of tests of two floats that stops where they have no order gets tests for NaN in front.

use crate::analyses::Analyses;
use crate::values::eval;
use crate::walk::deciding::ways::is_equality;
use ids::{Label, Run};
use machine::Width;
use mid::{BLOCKS, Cond, FloatCond, Func, INSTS, Inst, Operand, Reg, Term, Test};
use mid_flow::loops::Within;
use mid_func::operand::{reg, same, same_pair};
use support::run;

/// A branch on whether `low` is below `high`.
#[derive(Clone, Copy)]
struct Order {
    is_signed: bool,
    w: Width,
    low: Operand,
    high: Operand,
    below: Label,
    other: Label,
}

fn order_at(f: &Func, b: Label) -> Option<Order> {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    let Term::Branch {
        test: Test::Int { cond, w, lhs, rhs },
        yes,
        no,
    } = term
    else {
        return None;
    };
    let (low, high, below, other) = match cond {
        Cond::Ult | Cond::Slt => (lhs, rhs, yes, no),
        Cond::Ugt | Cond::Sgt => (rhs, lhs, yes, no),
        Cond::Uge | Cond::Sge => (lhs, rhs, no, yes),
        Cond::Ule | Cond::Sle => (rhs, lhs, no, yes),
        Cond::Eq | Cond::Ne => return None,
    };
    Some(Order {
        is_signed: eval::is_signed(cond),
        w,
        low,
        high,
        below,
        other,
    })
}

/// How many lines of the run do more than move, or `None` if one touches memory or calls.
fn work_in(f: &Func, insts: Run) -> Option<u32> {
    if !run::within(insts, INSTS) {
        return None;
    }
    let mut count = 0u32;
    for row in insts.first..insts.first + insts.len {
        match f.insts[row as usize] {
            Inst::Nop | Inst::Move { .. } => {}
            Inst::Bin { .. } | Inst::Set { .. } | Inst::Select { .. } | Inst::Lea { .. } => {
                count = count.saturating_add(1);
            }
            _ => return None,
        }
    }
    Some(count)
}

const MAX_WORK: u32 = 2;

/// Where a short block jumps.
fn past(f: &Func, b: Label) -> Option<Label> {
    let block = f.blocks[b.id as usize % BLOCKS];
    let Term::Jump { to } = block.term else {
        return None;
    };
    if work_in(f, block.insts)? <= MAX_WORK {
        Some(to)
    } else {
        None
    }
}

/// How many short blocks an arm may pass before it meets the other.
const MAX_BLOCKS: u32 = 2;

fn comes_to(f: &Func, from: Label, join: Label) -> bool {
    let mut at = from;
    for counter in 0..MAX_BLOCKS {
        if at.id == join.id {
            return true;
        }
        let Some(next) = past(f, at) else {
            return false;
        };
        at = next;
    }
    at.id == join.id
}

fn meet(f: &Func, one: Label, other: Label) -> bool {
    let mut at = one;
    for counter in 0..MAX_BLOCKS {
        if comes_to(f, other, at) {
            return true;
        }
        let Some(next) = past(f, at) else {
            return false;
        };
        at = next;
    }
    comes_to(f, other, at)
}

/// The block of the second branch, if block `b` ends in an order.
pub fn second(f: &Func, b: Label) -> Option<Label> {
    Some(order_at(f, b)?.other)
}

/// Where the second branch goes for the opposite order, which it tests or tells from a tie.
fn above(f: &Func, first: Order) -> Option<Label> {
    let term = f.blocks[first.other.id as usize % BLOCKS].term;
    if let Term::Branch {
        test: Test::Int { cond, w, lhs, rhs },
        yes,
        no,
    } = term
    {
        if is_equality(cond) && w == first.w && same_pair(lhs, rhs, first.low, first.high) {
            return Some(if cond == Cond::Eq { no } else { yes });
        }
    }
    let next = order_at(f, first.other)?;
    let is_opposite = same(first.low, next.high) && same(first.high, next.low);
    if is_opposite && first.is_signed == next.is_signed && first.w == next.w {
        Some(next.below)
    } else {
        None
    }
}

/// The most rows of a head that are read.
const MAX_CARRIED: u32 = 16;

/// Whether a side comes from the turn before, as the least key so far does. Such an order is well
/// predicted.
fn is_running(f: &Func, a: &Analyses, b: Label, order: Order) -> bool {
    // The block that tests is taken to head no loop.
    let around = a.loops.parent_loop[b.id as usize % BLOCKS];
    let Within::Loop { head } = around else {
        return false;
    };
    let insts = f.blocks[head.id as usize % BLOCKS].insts;
    for k in 0..insts.len.min(MAX_CARRIED) {
        let inst = f.insts[(insts.first as usize + k as usize) % INSTS];
        if let Inst::Move { dst, .. } = inst {
            if same(reg(dst), order.low) || same(reg(dst), order.high) {
                return true;
            }
        }
    }
    false
}

/// The test for a tie that block `b` is to make first.
pub fn first_test(f: &Func, a: &Analyses, b: Label) -> Option<Test> {
    let first = order_at(f, b)?;
    let apart = above(f, first)?;
    let rows = f.blocks[first.other.id as usize % BLOCKS].insts;
    let depth = a.loops.depth[b.id as usize % BLOCKS];
    let stays = depth == a.loops.depth[first.below.id as usize % BLOCKS]
        && depth == a.loops.depth[apart.id as usize % BLOCKS];
    if !stays || work_in(f, rows)? > 0 || !meet(f, first.below, apart) {
        return None;
    }
    if is_running(f, a, b, first) {
        return None;
    }
    Some(Test::Int {
        cond: Cond::Eq,
        w: first.w,
        lhs: first.low,
        rhs: first.high,
    })
}

/// The most tests in a row of one pair of floats.
pub const MAX_ROW: u32 = 3;

fn is_pair(test: Test, x: Reg, y: Reg) -> bool {
    match test {
        Test::Float { lhs, rhs, .. } => {
            (lhs.id == x.id && rhs.id == y.id) || (lhs.id == y.id && rhs.id == x.id)
        }
        Test::Int { .. } => false,
    }
}

/// The block that follows where the test of floats at the end of `b` fails, if it only tests the
/// same two.
pub fn next_in_row(f: &Func, b: Label) -> Option<Label> {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    let Term::Branch {
        test: Test::Float { lhs, rhs, .. },
        no,
        ..
    } = term
    else {
        return None;
    };
    let block = f.blocks[no.id as usize % BLOCKS];
    let Term::Branch { test, .. } = block.term else {
        return None;
    };
    if is_pair(test, lhs, rhs) && work_in(f, block.insts)? == 0 {
        Some(no)
    } else {
        None
    }
}

/// Whether each test after the one in `b` leads where `met` does, and the last else stops.
fn stops_unordered(f: &Func, b: Label, met: Label) -> bool {
    let mut at = b;
    for counter in 1..MAX_ROW {
        let Some(next) = next_in_row(f, at) else {
            return false;
        };
        let Term::Branch { yes, no, .. } = f.blocks[next.id as usize % BLOCKS].term else {
            return false;
        };
        if !meet(f, met, yes) {
            return false;
        }
        if let Term::Stuck = f.blocks[no.id as usize % BLOCKS].term {
            return true;
        }
        at = next;
    }
    false
}

/// The test that the float on this side of the branch at the end of `b` is a number.
pub fn is_number(f: &Func, b: Label, left: bool) -> Option<Test> {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    let Term::Branch {
        test: Test::Float {
            f: kind,
            lhs,
            rhs,
            ..
        },
        ..
    } = term
    else {
        return None;
    };
    let side = if left { lhs } else { rhs };
    Some(Test::Float {
        cond: FloatCond::Eq,
        f: kind,
        lhs: side,
        rhs: side,
    })
}

/// The test for NaN that block `b` is to make first.
pub fn first_float_test(f: &Func, b: Label) -> Option<Test> {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    let Term::Branch {
        test: Test::Float {
            cond: FloatCond::Lt,
            lhs,
            rhs,
            ..
        },
        yes,
        ..
    } = term
    else {
        return None;
    };
    if lhs.id != rhs.id && stops_unordered(f, b, yes) {
        is_number(f, b, true)
    } else {
        None
    }
}
