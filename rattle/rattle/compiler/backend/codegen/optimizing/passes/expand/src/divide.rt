// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A division of whole words, with a short way for the case that both fit in half a word, since a
//! 32-bit division is faster, and a remainder of a number that is likely below the divisor.

ghost { from Rattle.expand_theory.specs.Running use Armed, Begun, Expands, Plain, Unsigned };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use DivOp, Inst, Operand, UnOp };

use crate::emit::{bin, branch, has_room, test};
use ids::{Class, Label};
use machine::Size;
use mid::{BinOp, Cond, DivOp, Func, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg, same};
use support::word;

fn arm(out: &mut Func, block: Label, inst: Inst, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Plain inst }
    ensures { Sized out.new × Armed out.old out.new block.id inst next.id }
{
    build::start(out, block);
    build::push(out, inst);
    build::end(out, block, Term::Jump { to: next });
}

/// Whether the division stays one line. A constant `lhs` does, and so does any where the tables
/// are nearly full.
fn stays_long(out: &Func, lhs: Operand) -> bool
    requires { Sized out.now }
{
    if let Operand::Imm { .. } = lhs {
        return true;
    }
    !has_room(out)
}

/// Returns the open block in which the code after the division continues. One that `stays_long`
/// is a line of `block`, and any other ends `block`.
pub fn unsigned(out: &mut Func, block: Label, op: DivOp, dst: Reg, lhs: Operand, by: Reg) -> Label
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Unsigned op }
    ensures sized_begun { Sized out.new × (result.id < BLOCKS) × Begun out.new result.id }
    ensures expands {
        Expands out.old out.new block.id result.id
          (plain (Inst.Div op Size.S64 dst lhs (Operand.Reg by)))
    }
{
    let rhs = Operand::Reg { reg: by };
    let whole = Inst::Div {
        op,
        s: Size::S64,
        dst,
        lhs,
        rhs,
    };
    if stays_long(out, lhs) {
        build::push(out, whole);
        return block;
    }
    let either = bin(out, BinOp::Or, Size::S64, by, lhs);
    let high = bin(out, BinOp::Shr, Size::S64, either, imm(32));
    let short = build::label(out);
    let long = build::label(out);
    let next = build::label(out);
    branch(out, block, test(Cond::Eq, high, imm(0)), short, long);
    let half = Inst::Div {
        op,
        s: Size::S32,
        dst,
        lhs,
        rhs,
    };
    arm(out, short, half, next);
    arm(out, long, whole, next);
    build::start(out, next);
    next
}

/// Whether the tables have room, and the last line wrote the dividend by taking the divisor off, or
/// by a select that tests it. `simplify` writes these where it has taken the divisor off once.
fn is_near(out: &Func, near: Reg, by: Reg) -> bool
    requires { Sized out.now }
{
    if out.ninsts == 0 || !has_room(out) {
        return false;
    }
    let last = out.insts[out.ninsts - 1];
    match last {
        Inst::Select {
            test: Test::Int { lhs, rhs, .. },
            dst,
            ..
        } => dst.id == near.id && (same(lhs, reg(by)) || same(rhs, reg(by))),
        Inst::Bin {
            op: BinOp::Sub,
            dst,
            rhs,
            ..
        } => dst.id == near.id && same(rhs, reg(by)),
        _ => false,
    }
}

/// A number below the divisor is its own remainder. Returns the open block in which the code after
/// the division continues.
fn of_near(out: &mut Func, block: Label, s: Size, dst: Reg, near: Reg, by: Reg) -> Label
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures sized_begun { Sized out.new × (result.id < BLOCKS) × Begun out.new result.id }
    ensures expands {
        Expands out.old out.new block.id result.id
          (plain (Inst.Div DivOp.Rem s dst (Operand.Reg near) (Operand.Reg by)))
    }
{
    let w = word::width_of(s);
    let (lhs, rhs) = (reg(near), reg(by));
    let long = build::label(out);
    let short = build::label(out);
    let next = build::label(out);
    let cond = Cond::Uge;
    branch(out, block, Test::Int { cond, w, lhs, rhs }, long, short);
    let whole = Inst::Div {
        op: DivOp::Rem,
        s,
        dst,
        lhs,
        rhs,
    };
    arm(out, long, whole, next);
    let kept = Inst::Zext {
        from: w,
        dst,
        src: near,
    };
    arm(out, short, kept, next);
    build::start(out, next);
    next
}

/// Returns the open block in which the code after the division continues.
pub fn remainder(out: &mut Func, block: Label, s: Size, dst: Reg, lhs: Operand, by: Reg) -> Label
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures sized_begun { Sized out.new × (result.id < BLOCKS) × Begun out.new result.id }
    ensures expands {
        Expands out.old out.new block.id result.id
          (plain (Inst.Div DivOp.Rem s dst lhs (Operand.Reg by)))
    }
{
    if let Operand::Reg { reg: near } = lhs {
        if is_near(out, near, by) {
            return of_near(out, block, s, dst, near, by);
        }
    }
    if s == Size::S64 {
        return unsigned(out, block, DivOp::Rem, dst, lhs, by);
    }
    let whole = Inst::Div {
        op: DivOp::Rem,
        s,
        dst,
        lhs,
        rhs: reg(by),
    };
    build::push(out, whole);
    block
}

/// Writes `UnOp::Reciprocal` as a division. A divisor of 0 is made 1 first, so that it cannot trap.
pub fn reciprocal(out: &mut Func, s: Size, dst: Reg, src: Reg)
    requires { Sized out.old }
    ensures {
        Sized out.new
        × ((h : ℕ)
            → (Begun out.old h → Begun out.new h)
              × Expands out.old out.new h h (plain (Inst.Un UnOp.Reciprocal s dst src)))
    }
{
    let w = word::width_of(s);
    let none = build::fresh(out, Class::Int);
    let test = Test::Int {
        cond: Cond::Eq,
        w,
        lhs: Operand::Reg { reg: src },
        rhs: imm(0),
    };
    build::push(out, Inst::Set { test, dst: none });
    let by = bin(out, BinOp::Or, s, src, Operand::Reg { reg: none });
    let divided = Inst::Div {
        op: DivOp::Div,
        s,
        dst,
        lhs: imm(word::mask(w)),
        rhs: Operand::Reg { reg: by },
    };
    build::push(out, divided);
}
