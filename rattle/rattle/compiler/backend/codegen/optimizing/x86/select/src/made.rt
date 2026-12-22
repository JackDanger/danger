// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operation that made an operand, where the current instruction can absorb it.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.select_base.specs.Views use Defined, OperandOk };
ghost { from Rattle.select_base.types use defs-Found as Found };
ghost { from Rattle.x64_select.specs.At use Did, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Extending use ExtendedBy, MovedFrom };
ghost { from Rattle.x64_select.specs.Views use FlagBy, MadeBy, OneBit, PickedBy };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::cx::{Cx, is_reg};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, INSTS, Inst, Operand, Reg, Test, ThreeOp};
use mid_func::operand::{is_imm, same_pair};
use select_base::cx::class;
use select_base::defs;
use select_base::defs::Found;

/// The instruction at row `at` was `lhs op rhs`, and both still hold what it read.
#[derive(Clone, Copy)]
pub struct Made {
    pub op: BinOp,
    pub s: Size,
    pub lhs: Operand,
    pub rhs: Operand,
    pub at: u32,
}

/// The operation that made the operand, if only the instruction at `reader` reads it.
pub fn by_bin(cx: &mut Cx, operand: Operand, reader: u32) -> Option<Made>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × MadeBy cx.old operand result }
{
    let Operand::Reg { reg } = operand else {
        return None;
    };
    let point = cx.at;
    let Found::Def { inst, at } = defs::sole_def_for(cx, reg, point, reader) else {
        return None;
    };
    bin_of(cx, reg, inst, at)
}

/// The same, whatever else reads it.
pub fn by_any_bin(cx: &mut Cx, operand: Operand) -> Option<Made>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × MadeBy cx.old operand result }
{
    let Operand::Reg { reg } = operand else {
        return None;
    };
    let point = cx.at;
    let Found::Def { inst, at } = defs::writer(cx, reg, point) else {
        return None;
    };
    bin_of(cx, reg, inst, at)
}

fn bin_of(cx: &mut Cx, _reg: Reg, inst: Inst, at: u32) -> Option<Made>
    requires { Ready_ cx.old × Defined cx.old _reg.id cx.old.at (Found.Def inst at) }
    ensures { Did cx.old cx.new [] × MadeBy cx.old (Operand.Reg _reg) result }
{
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = inst
    else {
        return None;
    };
    if defs::operand_unchanged_since(cx, lhs, at) && defs::operand_unchanged_since(cx, rhs, at) {
        return Some(Made {
            op,
            s,
            lhs,
            rhs,
            at,
        });
    }
    None
}

/// The operand is the low bits of `src`, which still holds what was read.
#[derive(Clone, Copy)]
pub struct Extended {
    pub from: Width,
    pub src: Reg,
}

/// The extension that made the operand, if only the current instruction reads it.
pub fn by_zext(cx: &mut Cx, operand: Operand) -> Option<Extended>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × ExtendedBy cx.old operand result }
{
    let Operand::Reg { reg } = operand else {
        return None;
    };
    let point = cx.at;
    let Found::Def { inst, at } = defs::sole_def(cx, reg, point) else {
        return None;
    };
    zext_of(cx, reg, inst, at)
}

fn zext_of(cx: &mut Cx, _reg: Reg, inst: Inst, at: u32) -> Option<Extended>
    requires { Ready_ cx.old × Defined cx.old _reg.id cx.old.at (Found.Def inst at) }
    ensures { Did cx.old cx.new [] × ExtendedBy cx.old (Operand.Reg _reg) result }
{
    let Inst::Zext { from, src, .. } = inst else {
        return None;
    };
    if defs::operand_unchanged_since(cx, Operand::Reg { reg: src }, at) {
        return Some(Extended { from, src });
    }
    None
}

/// The vector register that a move brought the word from, whatever else reads it, with no store or
/// call since. A call would have to save that register.
pub fn by_move(cx: &mut Cx, reg: Reg) -> Option<Reg>
    requires { Ready_ cx.old × OperandOk cx.old (Operand.Reg reg) }
    ensures { Did cx.old cx.new [] × MovedFrom cx.old reg result }
{
    let point = cx.at;
    let Found::Def { inst, at } = defs::writer(cx, reg, point) else {
        return None;
    };
    if !defs::memory_unchanged_since(cx.f, at, point) {
        return None;
    }
    move_of(cx, reg, inst, at)
}

fn move_of(cx: &mut Cx, _reg: Reg, inst: Inst, at: u32) -> Option<Reg>
    requires { Ready_ cx.old × Defined cx.old _reg.id cx.old.at (Found.Def inst at) }
    ensures { Did cx.old cx.new [] × MovedFrom cx.old _reg result }
{
    let Inst::Move {
        src: Operand::Reg { reg: src },
        ..
    } = inst
    else {
        return None;
    };
    let is_float = class(cx.f, src) == Class::Float;
    if is_float && defs::operand_unchanged_since(cx, Operand::Reg { reg: src }, at) {
        return Some(src);
    }
    None
}

/// The instruction at row `at` set a flag by this test, whose operands still hold what it read.
#[derive(Clone, Copy)]
pub struct Flag {
    pub cond: Cond,
    pub w: Width,
    pub lhs: Operand,
    pub rhs: Operand,
    pub at: u32,
}

/// The instruction at row `at` was this select.
#[derive(Clone, Copy)]
pub struct Picked {
    pub test: Test,
    pub yes: Operand,
    pub no: Operand,
    pub at: u32,
}

/// How far apart two selects by one flag may stand, and how far above them the flag is looked for.
const MAX_APART: u32 = 3;

const MAX_ABOVE: u32 = 8;

/// A select by a test of words.
#[derive(Clone, Copy)]
struct Pick {
    dst: Reg,
    lhs: Operand,
    rhs: Operand,
    yes: Operand,
    no: Operand,
}

fn pick_at(f: &Func, row: u32) -> Option<Pick> {
    let line = f.insts[row as usize % INSTS];
    let Inst::Select { test, dst, yes, no } = line else {
        return None;
    };
    let Test::Int { lhs, rhs, .. } = test else {
        return None;
    };
    Some(Pick {
        dst,
        lhs,
        rhs,
        yes,
        no,
    })
}

fn maker_of(f: &Func, flag: Reg, point: u32) -> Option<Pick> {
    for row in point.saturating_sub(MAX_ABOVE)..point {
        if let Some(pick) = pick_at(f, row)
            && pick.dst.id == flag.id
        {
            return Some(pick);
        }
    }
    None
}

/// The nearest row before `point` that picks by the flag as well, where the two take the greater or
/// the lesser of two pairs. Each then compares for itself, which a loop waits for less.
fn first_to_pick(f: &Func, flag: Reg, point: u32) -> u32 {
    let (Some(maker), Some(last)) = (maker_of(f, flag, point), pick_at(f, point)) else {
        return point;
    };
    let is_upper = same_pair(last.yes, last.no, maker.lhs, maker.rhs);
    for apart in 1..=MAX_APART {
        let before = point.saturating_sub(apart);
        if let Some(other) = pick_at(f, before)
            && is_reg(other.lhs, flag)
            && (is_upper || same_pair(other.yes, other.no, maker.lhs, maker.rhs))
        {
            return before;
        }
    }
    point
}

/// The select that made the operand, if nothing that it read has changed since.
pub fn by_select(cx: &mut Cx, operand: Operand) -> Option<Picked>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × PickedBy cx.old operand result }
{
    let Operand::Reg { reg } = operand else {
        return None;
    };
    let point = cx.at;
    let first = first_to_pick(cx.f, reg, point);
    let Found::Def {
        inst: Inst::Select {
            test: Test::Int { cond, w, lhs, rhs },
            yes,
            no,
            ..
        },
        at,
    } = defs::sole_def_among(cx, reg, point, first, point)
    else {
        return None;
    };
    if !defs::operand_unchanged_since(cx, lhs, at) {
        return None;
    }
    if !defs::operand_unchanged_since(cx, rhs, at) {
        return None;
    }
    if !defs::operand_unchanged_since(cx, yes, at) {
        return None;
    }
    if !defs::operand_unchanged_since(cx, no, at) {
        return None;
    }
    Some(Picked {
        test: Test::Int { cond, w, lhs, rhs },
        yes,
        no,
        at,
    })
}

/// The test that set the flag in the operand, if only the instruction at `reader` reads it.
pub fn by_set_for(cx: &mut Cx, operand: Operand, reader: u32) -> Option<Flag>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × FlagBy cx.old operand result }
{
    by_set_among(cx, operand, reader, reader)
}

/// The same, where the rows from `first` to `last` may read it.
pub fn by_set_among(cx: &mut Cx, operand: Operand, first: u32, last: u32) -> Option<Flag>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × FlagBy cx.old operand result }
{
    let Operand::Reg { reg } = operand else {
        return None;
    };
    let point = cx.at;
    let Found::Def {
        inst: Inst::Set {
            test: Test::Int { cond, w, lhs, rhs },
            ..
        },
        at,
    } = defs::sole_def_among(cx, reg, point, first, last)
    else {
        return None;
    };
    if defs::operand_unchanged_since(cx, lhs, at) && defs::operand_unchanged_since(cx, rhs, at) {
        return Some(Flag {
            cond,
            w,
            lhs,
            rhs,
            at,
        });
    }
    None
}

/// Whether the operand is the carry of a step of a carry chain, if only the instruction at `reader`
/// reads it.
pub fn is_carry(cx: &mut Cx, operand: Operand, reader: u32) -> bool
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × (T result → OneBit cx.old operand) }
{
    let Operand::Reg { reg } = operand else {
        return false;
    };
    let point = cx.at;
    match defs::sole_def_for(cx, reg, point, reader) {
        Found::Def {
            inst: Inst::Three {
                op: ThreeOp::Carry { .. },
                ..
            },
            ..
        } => true,
        _ => false,
    }
}

pub fn by_set(cx: &mut Cx, operand: Operand) -> Option<Flag>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × FlagBy cx.old operand result }
{
    let at = cx.at;
    by_set_for(cx, operand, at)
}

/// How many rows the two quick looks read.
const NEAR: u32 = 8;

/// Whether one of the last rows is a `Set`: a cheap filter before the full search.
pub fn follows_flag(f: &Func, first: u32, point: u32) -> bool
    requires { Sized f.now × (point ≤ INSTS) }
{
    let mut at = point;
    while at > first && point - at < NEAR {
        at -= 1;
        if let Inst::Set { .. } = f.insts[at as usize] {
            return true;
        }
    }
    false
}

/// Whether one of the last rows is the upper half of a signed product, or adds a number into `a` or
/// `b`.
pub fn follows_step(f: &Func, first: u32, point: u32, a: Operand, b: Operand) -> bool
    requires { Sized f.now × (point ≤ INSTS) }
{
    let mut at = point;
    while at > first && point - at < NEAR {
        at -= 1;
        if let Inst::Bin { op, dst, rhs, .. } = f.insts[at as usize] {
            let steps = op == BinOp::Add && is_imm(rhs) && (is_reg(a, dst) || is_reg(b, dst));
            if steps || op == BinOp::MulHighSigned {
                return true;
            }
        }
    }
    false
}

/// Whether one of the last rows loads the operand.
pub fn follows_load(f: &Func, first: u32, point: u32, operand: Operand) -> bool
    requires { Sized f.now × (point ≤ INSTS) }
{
    let mut at = point;
    while at > first && point - at < NEAR {
        at -= 1;
        if let Inst::Load { dst, .. } = f.insts[at as usize] {
            if is_reg(operand, dst) {
                return true;
            }
        }
    }
    false
}
