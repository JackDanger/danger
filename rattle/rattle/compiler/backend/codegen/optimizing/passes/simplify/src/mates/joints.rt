// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How two neighboring lines go together.

use crate::mates::kinds::packs;
use machine::Width;
use mid::{Addr, BinOp, Both, Inst, LaneOp, Operand};
use mid_func::{lanes, operand};
use select_base::joints::{Sides, go_together};

/// How two lines go together.
#[derive(Clone, Copy)]
pub enum Joint {
    Apart,
    Loads,
    Stores,
    /// Each works on its own words.
    Wordwise,
    /// Both read the same two words.
    Zips,
    /// Each reads the two words of one register.
    Packs,
    /// Each looks in one half of a table, and `high` says that the first looks in the high one.
    Lookups { high: bool },
    /// They read three words, of which they share the middle one.
    Slides,
    /// The low and the high word of one `Block`.
    Blocks,
}

fn follows(low: Addr, high: Addr) -> bool {
    operand::same_start(low, high) && low.disp as i64 + 8 == high.disp as i64
}

fn lane_joint(op: LaneOp, lhs: Operand, rhs: Operand, w: Width, second: Inst) -> Joint {
    let Inst::Lanes {
        op: other,
        w: width,
        lhs: a,
        rhs: b,
        ..
    } = second
    else {
        return Joint::Apart;
    };
    if w != width {
        return Joint::Apart;
    }
    if let LaneOp::Pick { .. } = op {
        if let LaneOp::Pick { .. } = other {
            if lanes::same(op, other) || (operand::same(lhs, a) && operand::same(rhs, b)) {
                return Joint::Packs;
            }
        }
        return Joint::Apart;
    }
    if !go_together(op, other, Sides { lhs, rhs }, Sides { lhs: a, rhs: b }) {
        return Joint::Apart;
    }
    match op {
        LaneOp::Lookup { high } => Joint::Lookups { high },
        LaneOp::Slide { .. } if operand::same(rhs, a) => Joint::Slides,
        LaneOp::Slide { .. } => Joint::Apart,
        _ if !lanes::same(op, other) => Joint::Zips,
        _ if operand::is_imm(rhs) && !operand::same(rhs, b) => Joint::Apart,
        _ if packs(op) => Joint::Packs,
        _ => Joint::Wordwise,
    }
}

fn same_both(x: Both, y: Both) -> bool {
    x.low.id == y.low.id && x.high.id == y.high.id
}

pub fn joint_of(first: Inst, second: Inst) -> Joint {
    match first {
        Inst::Load {
            w: Width::W64,
            addr,
            ..
        } => match second {
            Inst::Load {
                w: Width::W64,
                addr: next,
                ..
            } if follows(addr, next) => Joint::Loads,
            _ => Joint::Apart,
        },
        Inst::Store {
            w: Width::W64,
            addr,
            ..
        } => match second {
            Inst::Store {
                w: Width::W64,
                addr: next,
                ..
            } if follows(addr, next) => Joint::Stores,
            _ => Joint::Apart,
        },
        Inst::Lanes {
            op,
            w,
            lhs,
            rhs,
            ..
        } => lane_joint(op, lhs, rhs, w, second),
        Inst::Block {
            op,
            high: false,
            a,
            b,
            c,
            ..
        } => match second {
            Inst::Block {
                op: other,
                high: true,
                a: same_a,
                b: same_b,
                c: same_c,
                ..
            } if op == other
                && same_both(a, same_a)
                && same_both(b, same_b)
                && same_both(c, same_c) => { Joint::Blocks }
            _ => Joint::Apart,
        },
        _ => Joint::Apart,
    }
}

/// Whether the third line joins two look-ups into one word. Selection makes one instruction of such
/// lines, unless the two are mates. Only the next line is read.
pub fn make_one_word(first: Inst, second: Inst, third: Inst) -> bool {
    match (first, second, third) {
        (
            Inst::Lanes {
                op: LaneOp::Lookup { .. },
                dst: a,
                rhs: at,
                ..
            },
            Inst::Lanes {
                op: LaneOp::Lookup { .. },
                dst: b,
                rhs: other,
                ..
            },
            Inst::Lanes {
                op: LaneOp::Each { op: BinOp::Or },
                lhs,
                rhs,
                ..
            },
        ) => {
            operand::same(at, other)
                && operand::same_pair(lhs, rhs, operand::reg(a), operand::reg(b))
        }
        _ => false,
    }
}
