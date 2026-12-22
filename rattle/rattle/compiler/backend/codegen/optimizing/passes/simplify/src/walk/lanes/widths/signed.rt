// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How many bits the signed numbers in lanes of 32 bits take, by the lines that made them.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.HighProducts use IsHalf, ShortLow, TakesIs };
ghost { from Rattle.walk_rules.specs.Lemmas.Gives use IsShort };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::picks::before_move;
use crate::walk::lanes::widths::products::is_small;
use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use ids::Class;
use machine::Width;
use mid::{BinOp, Inst, LaneOp, Operand, VectorOp};
use mid_func::lanes;
use mid_func::operand::reg;
use shallow::Descent;

/// How many lines `is_half` looks through.
const MAX_DEPTH: u32 = 6;

const ROOM: usize = MAX_DEPTH as usize + 1;

/// What nothing is known of: lanes of 32 bits hold numbers of 31 bits and a sign.
const ANY: u32 = 31;

/// What a number of 16 bits takes, without its sign.
const HALF: u32 = 15;

fn is_short_width(w: Width) -> bool
    ensures { T result → IsShort w }
{
    match w {
        Width::W8 | Width::W16 => true,
        _ => false,
    }
}

/// Whether the low lane came from a general register that holds a signed number of 16 bits.
fn is_short(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → ShortLow w.now a }
{
    let Operand::Reg { reg: held } = a else {
        return false;
    };
    let from = before_move(w, held, Class::Float);
    match def(w.out, &w.t.values, reg(from)) {
        Inst::Sext { from: width, .. } => is_short_width(width),
        _ => false,
    }
}

/// How many bits the lanes of a word need, without the sign.
#[derive(Clone, Copy)]
enum Takes {
    /// At most `k`: each lane lies within 2^k of 0.
    Bits { k: u32 },
    /// One more than the wider of two words needs, as their sum or difference does.
    OneMore { than: Operand, and: Operand },
    /// `by` fewer than a word needs, as its shift to the right does.
    Fewer { than: Operand, by: u32 },
}

fn takes(w: &Walk, a: Operand, depth: u32) -> Takes
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { TakesIs w.now a depth result }
{
    let (half, any) = (Takes::Bits { k: HALF }, Takes::Bits { k: ANY });
    if is_small(w, a) {
        return half;
    }
    let Some(line) = defined(w, a) else {
        return any;
    };
    if depth == 0 {
        return any;
    }
    if lanes::same(line.op, LaneOp::Pick { low: 0, high: 0 }) {
        if is_short(w, line.lhs) {
            return half;
        }
    }
    let (than, and) = (line.lhs, line.rhs);
    match line.op {
        LaneOp::Vector {
            op: VectorOp::ExtendLow,
        } if line.w == Width::W16 => half,
        LaneOp::Vector {
            op: VectorOp::ExtendHigh,
        } if line.w == Width::W16 => half,
        LaneOp::Each { op: BinOp::Add } if line.w == Width::W32 => Takes::OneMore { than, and },
        LaneOp::Each { op: BinOp::Sub } if line.w == Width::W32 => {
            if is_small(w, line.lhs) {
                if is_small(w, line.rhs) {
                    return half;
                }
            }
            Takes::OneMore { than, and }
        }
        LaneOp::Each { op: BinOp::And } if is_small(w, line.rhs) => half,
        LaneOp::ShiftAnd { .. } if is_small(w, line.rhs) => half,
        LaneOp::Vector { op: VectorOp::Shr } if line.w == Width::W32 => match line.rhs {
            Operand::Imm { bits } if bits > 0 && bits < 32 => Takes::Bits {
                k: 32 - bits as u32,
            },
            _ => any,
        },
        LaneOp::Vector { op: VectorOp::Sar } if line.w == Width::W32 => match line.rhs {
            Operand::Imm { bits } if bits < 32 => Takes::Fewer {
                than,
                by: bits as u32,
            },
            _ => any,
        },
        _ => any,
    }
}

/// Whether each lane of 32 bits is a signed number of 16.
pub fn is_half(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → IsHalf w.now a }
{
    // Each word goes with the most bits that it may need.
    let mut words = Descent::<_, ROOM>::new((a, HALF), MAX_DEPTH);
    while let Some(((word, most), depth)) = words.next() {
        match takes(w, word, depth) {
            Takes::Bits { k } if k <= most => {}
            Takes::OneMore { than, and } if most > 0 => {
                words.enter_both((than, most - 1), (and, most - 1));
            }
            Takes::Fewer { than, by } => words.enter((than, (most + by).min(ANY - 1))),
            _ => return false,
        }
    }
    true
}
