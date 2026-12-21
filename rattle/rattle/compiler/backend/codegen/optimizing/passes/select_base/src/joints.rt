// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What two neighboring lines do together: on the two words of a vector register, or as the two
//! halves of a product.

ghost { from Rattle.machine.types use Size, Width };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.types use Inst, Inst as MidInst, Operand, ThreeOp as MidThree };
ghost {
  from Rattle.select_base.specs.Joints use
    Agree, Describes, Follows, Joined, Picks as IsChoice, mid_block, mid_lanes, mid_load, mid_move,
    mid_store
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::cx::are_mates;
use machine::{Size, Width};
use mid::{Addr, BinOp, BlockOp, Both, Func, Inst, LaneOp, Operand, REGS, Reg, ThreeOp, VectorOp};
use mid_func::{lanes, operand};

/// The operands of a line.
#[derive(Clone, Copy)]
pub struct Sides {
    pub lhs: Operand,
    pub rhs: Operand,
}

/// Two of the four lanes of 32 bits.
#[derive(Clone, Copy)]
pub struct Choice {
    pub low: u8,
    pub high: u8,
}

impl Sides {
    pub fn same(self, other: Sides) -> bool
        ensures { T result → self ≡ other }
    {
        operand::same(self.lhs, other.lhs) && operand::same(self.rhs, other.rhs)
    }
}

/// A choice among the lanes of two words.
#[derive(Clone, Copy)]
pub struct Picking {
    pub of: Sides,
    pub lanes: Choice,
}

/// What two lines do together. `low` and `high` are mates.
#[derive(Clone, Copy)]
pub enum Joint {
    Load { low: Reg, high: Reg, addr: Addr },
    Store { addr: Addr, low: Reg, high: Reg },
    Move { low: Reg, high: Reg, from: Sides },
    Lanes {
        op: LaneOp,
        w: Width,
        low: Reg,
        high: Reg,
        of_low: Sides,
        of_high: Sides,
    },
    Picks {
        low: Reg,
        high: Reg,
        for_low: Picking,
        for_high: Picking,
    },
    /// The halves of the product of two words. Only unsigned halves may come in either order.
    Product {
        signed: bool,
        low: Reg,
        high: Reg,
        of: Sides,
    },
    Block {
        op: BlockOp,
        low: Reg,
        high: Reg,
        a: Both,
        b: Both,
        c: Both,
    },
    /// The word and the carry of one step of a carry chain.
    Carried {
        less: bool,
        sum: Reg,
        carry: Reg,
        a: Reg,
        b: Reg,
        c: Reg,
    },
    Apart,
}

fn mates(f: &Func, low: Reg, high: Reg) -> bool
    requires { Sized f.now }
{
    (low.id as usize) < REGS && (high.id as usize) < REGS && are_mates(f, low, high)
}

/// Whether `high` is the address 8 bytes after `low`.
fn follows(low: Addr, high: Addr) -> bool
    ensures { T result → Follows low high }
{
    operand::same_start(low, high) && low.disp as i64 + 8 == high.disp as i64
}

fn loads(f: &Func, low: Reg, addr: Addr, second: Inst) -> Joint
    requires { Sized f.now }
    ensures { Describes (mid_load Width.W64 low addr) second result }
{
    if let Inst::Load {
        w,
        dst: high,
        addr: next,
    } = second
    {
        if w == Width::W64 && mates(f, low, high) && follows(addr, next) {
            return Joint::Load { low, high, addr };
        }
    }
    Joint::Apart
}

fn stores(f: &Func, addr: Addr, low: Reg, second: Inst) -> Joint
    requires { Sized f.now }
    ensures { Describes (mid_store Width.W64 addr (Operand.Reg low)) second result }
{
    if let Inst::Store { w, addr: next, src } = second {
        if let Operand::Reg { reg: high } = src {
            if w == Width::W64 && mates(f, low, high) && follows(addr, next) {
                return Joint::Store { addr, low, high };
            }
        }
    }
    Joint::Apart
}

fn moves(f: &Func, low: Reg, lhs: Operand, second: Inst) -> Joint
    requires { Sized f.now }
    ensures { Describes (mid_move low lhs) second result }
{
    if let Inst::Move {
        dst: high,
        src: rhs,
    } = second
    {
        if mates(f, low, high) {
            let from = Sides { lhs, rhs };
            return Joint::Move { low, high, from };
        }
    }
    Joint::Apart
}

/// Whether the two lines have the shape of one piece of code, `op` of `low` and `other` of `high`.
/// A processor refuses in `together` what it lacks.
pub fn go_together(op: LaneOp, other: LaneOp, low: Sides, high: Sides) -> bool
    ensures { T result → Agree op other low high }
{
    if let LaneOp::Lookup { high: half } = op {
        return lanes::same(other, LaneOp::Lookup { high: !half });
    }
    let same = lanes::same(op, other);
    let LaneOp::Vector { op: kind } = op else {
        return same;
    };
    if let Some(op) = lanes::on_high_half(kind) {
        return lanes::same(other, LaneOp::Vector { op }) && operand::same(low.rhs, high.rhs);
    }
    match kind {
        VectorOp::Shl | VectorOp::Shr | VectorOp::Sar | VectorOp::Rol => {
            same && operand::same(low.rhs, high.rhs)
        }
        VectorOp::ZipLow => {
            let zip_high = LaneOp::Vector {
                op: VectorOp::ZipHigh,
            };
            lanes::same(other, zip_high)
                && operand::same(low.lhs, high.lhs)
                && operand::same(low.rhs, high.rhs)
        }
        VectorOp::MulLongLow => {
            let on_high = LaneOp::Vector {
                op: VectorOp::MulLongHigh,
            };
            lanes::same(other, on_high)
                && operand::same(low.lhs, high.lhs)
                && operand::same(low.rhs, high.rhs)
        }
        VectorOp::ZipHigh
        | VectorOp::MulLongHigh
        | VectorOp::SpreadHigh
        | VectorOp::ExtendHigh
        | VectorOp::WidenFloatHigh
        | VectorOp::IntToDoubleHigh
        | VectorOp::Tops => false,
        _ => same,
    }
}

fn lane_lines(f: &Func, op: LaneOp, w: Width, low: Reg, of_low: Sides, second: Inst) -> Joint
    requires { Sized f.now }
    ensures { Describes (mid_lanes op w low of_low.lhs of_low.rhs) second result }
{
    if let Inst::Lanes {
        op: other,
        w: width,
        dst: high,
        lhs,
        rhs,
    } = second
    {
        let of_high = Sides { lhs, rhs };
        if mates(f, low, high) && w == width && go_together(op, other, of_low, of_high) {
            return Joint::Lanes {
                op,
                w,
                low,
                high,
                of_low,
                of_high,
            };
        }
    }
    Joint::Apart
}

/// The lanes that the operation picks, if it is a `Pick` among four.
fn choice_of(op: LaneOp) -> Option<Choice>
    ensures { IsChoice op result }
{
    match op {
        LaneOp::Pick { low, high } if low < 4 && high < 4 => Some(Choice { low, high }),
        _ => None,
    }
}

fn picks(f: &Func, op: LaneOp, w: Width, low: Reg, of: Sides, second: Inst) -> Joint
    requires { Sized f.now }
    ensures { Describes (mid_lanes op w low of.lhs of.rhs) second result }
{
    let Some(lanes) = choice_of(op) else {
        return lane_lines(f, op, w, low, of, second);
    };
    if let Inst::Lanes {
        op: other,
        w: width,
        dst: high,
        lhs,
        rhs,
    } = second
    {
        if let Some(above) = choice_of(other) {
            if w == width && mates(f, low, high) {
                return Joint::Picks {
                    low,
                    high,
                    for_low: Picking { of, lanes },
                    for_high: Picking {
                        of: Sides { lhs, rhs },
                        lanes: above,
                    },
                };
            }
        }
    }
    Joint::Apart
}

fn halves(op: BinOp, dst: Reg, of: Sides, second: Inst) -> Joint
    ensures { Describes (Inst.Bin op Size.S64 dst of.lhs of.rhs) second result }
{
    let Inst::Bin {
        op: other,
        s: Size::S64,
        dst: next,
        lhs,
        rhs,
    } = second
    else {
        return Joint::Apart;
    };
    if !operand::same(of.lhs, lhs) || !operand::same(of.rhs, rhs) || dst.id == next.id {
        return Joint::Apart;
    }
    match (op, other) {
        (BinOp::Mul, BinOp::MulHighSigned) => Joint::Product {
            signed: true,
            low: dst,
            high: next,
            of,
        },
        (BinOp::Mul, BinOp::MulHigh) => Joint::Product {
            signed: false,
            low: dst,
            high: next,
            of,
        },
        (BinOp::MulHigh, BinOp::Mul) => Joint::Product {
            signed: false,
            low: next,
            high: dst,
            of,
        },
        _ => Joint::Apart,
    }
}

fn same_both(x: Both, y: Both) -> bool
    ensures { T result → x ≡ y }
{
    x.low.id == y.low.id && x.high.id == y.high.id
}

fn blocks(f: &Func, op: BlockOp, low: Reg, a: Both, b: Both, c: Both, second: Inst) -> Joint
    requires { Sized f.now }
    ensures { Describes (mid_block op false low a b c) second result }
{
    if let Inst::Block {
        op: other,
        high: true,
        dst: high,
        a: a2,
        b: b2,
        c: c2,
    } = second
    {
        let same = same_both(a, a2) && same_both(b, b2) && same_both(c, c2);
        if op == other && same && mates(f, low, high) {
            return Joint::Block {
                op,
                low,
                high,
                a,
                b,
                c,
            };
        }
    }
    Joint::Apart
}

/// The carry of a step of a carry chain, and the line that gives its word, if `second` is that
/// line.
fn carried(less: bool, carry: Reg, a: Reg, b: Reg, c: Reg, second: Inst) -> Joint
    ensures { Describes (MidInst.Three (MidThree.Carry less) carry a b c) second result }
{
    let Inst::Three {
        op: ThreeOp::Sum { less: other },
        dst: sum,
        a: x,
        b: y,
        c: z,
    } = second
    else {
        return Joint::Apart;
    };
    if other == less && x.id == a.id && y.id == b.id && z.id == c.id && sum.id != carry.id {
        Joint::Carried {
            less,
            sum,
            carry,
            a,
            b,
            c,
        }
    } else {
        Joint::Apart
    }
}

/// What two lines do together: `first` on the low word and `second` on the high one.
pub fn joint_of(f: &Func, first: Inst, second: Inst) -> Joint
    requires { Sized f.now }
    ensures { Describes first second result }
{
    match first {
        Inst::Load {
            w: Width::W64,
            dst,
            addr,
        } => loads(f, dst, addr, second),
        Inst::Store {
            w: Width::W64,
            addr,
            src: Operand::Reg { reg },
        } => stores(f, addr, reg, second),
        Inst::Move { dst, src } => moves(f, dst, src, second),
        Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        } => picks(f, op, w, dst, Sides { lhs, rhs }, second),
        Inst::Bin {
            op,
            s: Size::S64,
            dst,
            lhs,
            rhs,
        } => halves(op, dst, Sides { lhs, rhs }, second),
        Inst::Block {
            op,
            high: false,
            dst,
            a,
            b,
            c,
        } => blocks(f, op, dst, a, b, c, second),
        Inst::Three {
            op: ThreeOp::Carry { less },
            dst,
            a,
            b,
            c,
        } => carried(less, dst, a, b, c, second),
        _ => Joint::Apart,
    }
}

/// Whether `pairs::pair` takes the lines.
pub fn joins(joint: Joint) -> bool
    ensures { T result → Joined joint }
{
    match joint {
        Joint::Apart => false,
        _ => true,
    }
}
