// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One line's share of a line on lanes.

ghost { from Rattle.lanes_theory.specs.Lane use Cuts };
ghost { from Rattle.mid.types use VectorOp };
ghost {
  from Rattle.simplify.specs.Checks.Sharing use
    BinShare, Commutes, CountedBy, Covers, DroppedOf, GivesSmall, HalvedOf, JoinOf, LaneOf, LoadOf,
    LoweredOf, Past, PickOf, RaisedOf, SelectShare, ShiftOf, UnShare, WithNumber
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::eval::swapped;
use crate::walk::memory::address::{Step, offset_addr};
use machine::{Float, Size, Width};
use mid::{Addr, BinOp, Inst, LaneOp, Operand, Reg, Test, UnOp, VectorOp};
use mid_func::operand::{imm, reg, same, same_addr};
use support::word;

#[derive(Clone, Copy)]
pub enum Lane {
    Both(LaneOp, Operand, Operand),
    Count(VectorOp, Operand, u64),
    Move(Operand),
    Load(Addr),
    Other,
}

pub fn cuts(op: BinOp) -> bool
    ensures { T result → Cuts op }
{
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor => true,
        _ => false,
    }
}

pub fn commutes(op: LaneOp) -> bool
    ensures { T result → Commutes op }
{
    let LaneOp::Each { op } = op else {
        return false;
    };
    match op {
        BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor => true,
        _ => false,
    }
}

fn counting(op: BinOp, s: Size, w: Width) -> Option<VectorOp>
    ensures { IfSome result (CountedBy op s w) }
{
    if let BinOp::Shl = op {
        return Some(VectorOp::Shl);
    }
    if let (BinOp::Shr, Size::S64, Width::W64) = (op, s, w) {
        return Some(VectorOp::Shr);
    }
    let (Size::S32, Width::W32) = (s, w) else {
        return None;
    };
    match op {
        BinOp::Shr => Some(VectorOp::Shr),
        BinOp::Sar => Some(VectorOp::Sar),
        BinOp::Rol => Some(VectorOp::Rol),
        _ => None,
    }
}

pub fn covers(s: Size, w: Width) -> bool
    ensures { T result → Covers s w }
{
    match (s, w) {
        (Size::S32, Width::W64) => false,
        _ => true,
    }
}

fn of_bin(op: BinOp, s: Size, lhs: Operand, rhs: Operand, w: Width) -> Lane
    ensures { BinShare op s lhs rhs w result }
{
    if !covers(s, w) {
        return Lane::Other;
    }
    if cuts(op) {
        return Lane::Both(LaneOp::Each { op }, lhs, rhs);
    }
    let Operand::Imm { bits } = rhs else {
        return Lane::Other;
    };
    if bits == 0 || bits >= word::bits(w) as u64 {
        return Lane::Other;
    }
    match counting(op, s, w) {
        Some(on) => Lane::Count(on, lhs, bits),
        None => Lane::Other,
    }
}

fn of_select(test: Test, yes: Operand, no: Operand, w: Width) -> Lane
    ensures { SelectShare test yes no w result }
{
    let Test::Int {
        cond,
        w: tested,
        lhs,
        rhs,
    } = test
    else {
        return Lane::Other;
    };
    if tested != w {
        return Lane::Other;
    }
    if same(yes, lhs) && same(no, rhs) {
        return Lane::Both(LaneOp::Choose { cond }, yes, no);
    }
    if same(yes, rhs) && same(no, lhs) {
        let cond = swapped(cond);
        return Lane::Both(LaneOp::Choose { cond }, yes, no);
    }
    Lane::Other
}

/// A complement is an exclusive or with ones.
fn of_un(op: UnOp, s: Size, src: Reg, w: Width) -> Lane
    ensures { UnShare op s src w result }
{
    match (op, s, w) {
        (UnOp::Not, Size::S64, Width::W64) => {
            Lane::Both(LaneOp::Each { op: BinOp::Xor }, reg(src), imm(u64::MAX))
        }
        _ => Lane::Other,
    }
}

pub fn lane_of(inst: Inst, w: Width) -> Lane
    ensures { LaneOf inst w result }
{
    if let Inst::Un { op, s, src, .. } = inst {
        return of_un(op, s, src, w);
    }
    match inst {
        Inst::Bin {
            op,
            s,
            lhs,
            rhs,
            ..
        } => of_bin(op, s, lhs, rhs, w),
        Inst::Select { test, yes, no, .. } => of_select(test, yes, no, w),
        Inst::FloatBin {
            op,
            f,
            lhs,
            rhs,
            ..
        } => match (f, w) {
            (Float::F32, Width::W32) => Lane::Both(LaneOp::Float { op }, reg(lhs), reg(rhs)),
            _ => Lane::Other,
        },
        Inst::Move { src, .. } => Lane::Move(src),
        Inst::Zext { from, src, .. } if from == w => Lane::Move(reg(src)),
        Inst::Load {
            w: loaded,
            addr,
            ..
        } if loaded == w => Lane::Load(addr),
        _ => Lane::Other,
    }
}

pub fn is_past(first: Addr, other: Addr, bytes: u64) -> bool
    ensures { T result → Past first other bytes }
{
    match offset_addr(first.base, first.index, first.disp, bytes) {
        Step::To { addr } => same_addr(addr, other),
        Step::Done => false,
    }
}

/// The two operands of an or of words.
pub fn joined(inst: Inst) -> Option<(Operand, Operand)>
    ensures { IfSome result (JoinOf inst) }
{
    match inst {
        Inst::Bin {
            op: BinOp::Or,
            s: Size::S64,
            lhs,
            rhs,
            ..
        } => Some((lhs, rhs)),
        _ => None,
    }
}

/// The number that the line makes the high half of a word.
pub fn raised(inst: Inst) -> Option<Operand>
    ensures { IfSome result (RaisedOf inst) }
{
    match inst {
        Inst::Bin {
            op: BinOp::Shl,
            s: Size::S64,
            lhs,
            rhs: Operand::Imm { bits: 32 },
            ..
        } => Some(lhs),
        _ => None,
    }
}

/// The word whose high half the line takes.
pub fn lowered(inst: Inst) -> Option<Operand>
    ensures { IfSome result (LoweredOf inst) }
{
    match inst {
        Inst::Bin {
            op: BinOp::Shr,
            s: Size::S64,
            lhs,
            rhs: Operand::Imm { bits: 32 },
            ..
        } => Some(lhs),
        _ => None,
    }
}

/// The word whose low half the line takes.
pub fn halved(inst: Inst) -> Option<Reg>
    ensures { IfSome result (HalvedOf inst) }
{
    match inst {
        Inst::Zext {
            from: Width::W32,
            src,
            ..
        } => Some(src),
        _ => None,
    }
}

pub fn loaded(inst: Inst) -> Option<(Width, Addr)>
    ensures { IfSome result (LoadOf inst) }
{
    match inst {
        Inst::Load { w, addr, .. } => Some((w, addr)),
        _ => None,
    }
}

/// The first operand of that operation on a word and that number.
pub fn with_number(inst: Inst, of: BinOp, number: u64) -> Option<Operand>
    ensures { IfSome result (WithNumber inst of number) }
{
    match inst {
        Inst::Bin {
            op,
            s: Size::S64,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } => {
            if op != of || bits != number {
                return None;
            }
            Some(lhs)
        }
        _ => None,
    }
}

/// The word whose halves the line shifts left, and the count.
pub fn shifted_up(inst: Inst) -> Option<(Operand, u64)>
    ensures { IfSome result (ShiftOf VectorOp.Shl inst) }
{
    match inst {
        Inst::Lanes {
            op: LaneOp::Vector { op: VectorOp::Shl },
            w: Width::W32,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } => Some((lhs, bits)),
        _ => None,
    }
}

pub fn shifted_down(inst: Inst) -> Option<(Operand, u64)>
    ensures { IfSome result (ShiftOf VectorOp.Shr inst) }
{
    match inst {
        Inst::Lanes {
            op: LaneOp::Vector { op: VectorOp::Shr },
            w: Width::W32,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } => Some((lhs, bits)),
        _ => None,
    }
}

/// The word whose low bits the line drops, and how many.
pub fn dropped(inst: Inst) -> Option<(Reg, Operand)>
    ensures { IfSome result (DroppedOf inst) }
{
    match inst {
        Inst::Bin {
            op: BinOp::Shr,
            s: Size::S64,
            lhs: Operand::Reg { reg },
            rhs,
            ..
        } => Some((reg, rhs)),
        _ => None,
    }
}

/// The two lanes that the line picks, and the words that it picks them from.
pub fn picked(inst: Inst) -> Option<((u8, u8), (Operand, Operand))>
    ensures { IfSome result (PickOf inst) }
{
    match inst {
        Inst::Lanes {
            op: LaneOp::Pick { low, high },
            lhs,
            rhs,
            ..
        } => Some(((low, high), (lhs, rhs))),
        _ => None,
    }
}

fn gives_word(inst: Inst, w: Width) -> bool
    ensures { T result → GivesSmall inst w }
{
    let Width::W64 = w else {
        return false;
    };
    match inst {
        Inst::Bin { s: Size::S64, .. } => true,
        Inst::Un {
            op: UnOp::Not,
            s: Size::S64,
            ..
        } => true,
        _ => false,
    }
}

/// Whether the line's result fits the width, whatever it reads.
pub fn gives_small(inst: Inst, w: Width) -> bool
    ensures { T result → GivesSmall inst w }
{
    let bits = word::bits(w);
    if gives_word(inst, w) {
        return true;
    }
    if let Some(_) = lowered(inst) {
        return bits >= 32;
    }
    match inst {
        Inst::Bin { s: Size::S32, .. } => bits >= 32,
        Inst::FloatBin { f: Float::F32, .. } => bits >= 32,
        Inst::Zext { from, .. } => word::bits(from) <= bits,
        Inst::Load { w: loaded, .. } => word::bits(loaded) <= bits,
        _ => false,
    }
}
