// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops over items whose narrow fields all go through like lines, in place. A fast loop takes as
//! many items in a turn as fill whole registers, and `sink::merged` then works on their words.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::unroll::counted::Tables;
use crate::unroll::measure::def;
use ids::Run;
use machine::Width;
use mid::{Addr, Base, BinOp, FloatOp, Func, Index, Inst, Operand};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same, same_start};
use support::word;

/// How many lines may lead from a field's load to its store.
const MAX_LINES: u32 = 6;

/// The bytes of the widest register.
const WIDE: u32 = 32;

/// Whether `sink::merged` does it to fields of this width.
fn is_on_words(op: BinOp, w: Width) -> bool {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor => true,
        BinOp::Mul => w != Width::W8,
        _ => false,
    }
}

/// The operands that hold the fields, if the lines are alike but for them.
fn alike(a: Inst, b: Inst, w: Width) -> Option<(Operand, Operand)> {
    match (a, b) {
        (
            Inst::Bin { op, lhs, rhs, .. },
            Inst::Bin {
                op: other,
                lhs: x,
                rhs: y,
                ..
            },
        ) if op == other && is_on_words(op, w) => {
            if same(rhs, y) {
                Some((lhs, x))
            } else {
                same(lhs, x).then_some((rhs, y))
            }
        }
        (
            Inst::FloatBin { op, lhs, rhs, .. },
            Inst::FloatBin {
                op: other,
                lhs: x,
                rhs: y,
                ..
            },
        ) if lanes::same_float(op, other) => {
            if rhs.id == y.id {
                Some((reg(lhs), reg(x)))
            } else {
                (lhs.id == x.id).then_some((reg(rhs), reg(y)))
            }
        }
        (Inst::Zext { from, src, .. }, Inst::Zext { src: x, .. }) if from == w => {
            Some((reg(src), reg(x)))
        }
        _ => None,
    }
}

/// Where a field is stored, and what.
type Field = (Addr, Operand);

/// Whether like lines make the two words of what lies where they are stored.
fn go_alike(f: &Func, t: &Tables, w: Width, first: Field, other: Field) -> bool
    requires { Good f.now }
{
    let (mut a, mut b) = (first.1, other.1);
    for counter in 0..MAX_LINES {
        let (Operand::Reg { reg: x }, Operand::Reg { reg: y }) = (a, b) else {
            return false;
        };
        let (made, also) = (def(f, t, x), def(f, t, y));
        if let (Inst::Load { addr, .. }, Inst::Load { addr: next, .. }) = (made, also) {
            return is_at(addr, first.0) && is_at(next, other.0);
        }
        let Some(fields) = alike(made, also, w) else {
            return false;
        };
        (a, b) = fields;
    }
    false
}

fn is_at(a: Addr, b: Addr) -> bool {
    same_start(a, b) && a.disp == b.disp
}

/// Whether a line moves the start of the address on by that much.
fn steps(f: &Func, rows: Run, first: Addr, bytes: u32) -> bool
    requires { Good f.now × Within_ rows f.now.ninsts }
{
    let (Base::Reg { reg: start }, Index::None) = (first.base, first.index) else {
        return false;
    };
    for row in rows.first..rows.first + rows.len {
        let line = f.insts[row as usize];
        match line {
            Inst::Lea { addr, .. } if same_start(addr, first) => {
                return addr.disp as i64 == bytes as i64;
            }
            Inst::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } if same(lhs, reg(start)) => return same(rhs, imm(bytes as u64)),
            _ => {}
        }
    }
    false
}

/// How many turns fill whole registers, or 0. The fields must fill the item, in their order.
pub fn turns(f: &Func, t: &Tables, rows: Run) -> u32
    requires { Good f.now × Within_ rows f.now.ninsts }
{
    let mut first: Option<Field> = None;
    let (mut fields, mut bytes) = (0u32, 0u32);
    for row in rows.first..rows.first + rows.len {
        let line = f.insts[row as usize];
        let Inst::Store { w, addr, src } = line else {
            continue;
        };
        if w == Width::W64 || fields >= 4 {
            return 0;
        }
        if let Some(before) = first {
            let is_next = addr.disp as i64 == before.0.disp as i64 + bytes as i64;
            if !is_next || !go_alike(f, t, w, before, (addr, src)) {
                return 0;
            }
        } else {
            first = Some((addr, src));
        }
        fields += 1;
        bytes = fields * word::bytes(w);
    }
    let Some((item, _)) = first else {
        return 0;
    };
    if !steps(f, rows, item, bytes) {
        return 0;
    }
    match (fields, bytes) {
        (0 | 1, _) => 0,
        (_, 2 | 4 | 8 | 16) => (WIDE / bytes).min(8),
        (_, 3) => 16,
        _ => 8,
    }
}

/// Such a loop is likely to be as long each time, and its products may share registers.
pub fn multiplies_floats(f: &Func, insts: Run) -> bool {
    let rows = f.insts.iter().skip(insts.first as usize);
    rows.take(insts.len as usize).any(|line| {
        matches!(
            *line,
            Inst::FloatBin {
                op: FloatOp::Mul,
                ..
            }
        )
    })
}
