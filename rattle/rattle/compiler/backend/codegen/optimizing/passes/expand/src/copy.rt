// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A long copy as a loop over pieces, and one short copy of what is left.

ghost { from Rattle.expand.specs.View use Fair, view_of };
ghost { from Rattle.expand_theory.specs.Lemmas.Copies.Copy use at };
ghost { from Rattle.expand_theory.specs.Lemmas.Written use Downed, Looped, Upped, copy_lines };
ghost { from Rattle.expand_theory.specs.Running use Begun, Expands, Into, Lines };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use Inst };
ghost { from RattleIntegers.Integer use magnitude as nat_abs };
ghost { from RattleLemmas.Widths use of_ℤ as of_z, w64 };

use crate::emit::{bin_to, branch, test};
use ids::{Class, Label};
use machine::{Scale, Size};
use mid::{
    Addr, Base, BinOp, Cond, Func, Index, Inst, MAX_APART_COPY, MAX_LONG_COPY, Operand, Reg, Term,
};
use mid_func::build;
use mid_func::operand::imm;
use support::word;

const PIECE: i32 = 128;

/// The addresses of the two ranges, and how many of the bytes the loop moves.
#[derive(Drop)]
struct Ranges {
    dst: Reg,
    src: Reg,
    whole: i32,
    rest: i32,
    apart: bool,
}

pub fn address(out: &mut Func, addr: Addr) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (Inst.Lea result addr) result }
{
    let dst = build::fresh(out, Class::Int);
    build::push(out, Inst::Lea { dst, addr });
    dst
}

pub fn at(reg: Reg, index: Index, disp: i32) -> Addr
    ensures { result ≡ at reg index disp }
{
    let base = Base::Reg { reg };
    Addr { base, index, disp }
}

fn part(out: &mut Func, r: &Ranges, index: Index, disp: i32, bytes: i32)
    requires { Sized out.old × (bytes ≡ pos (nat_abs bytes)) }
    ensures {
        Sized out.new
        × Lines out.old out.new (copy_lines (view_of r.now) index disp (nat_abs bytes))
    }
{
    if bytes > 0 {
        let dst = at(r.dst, index, disp);
        let src = at(r.src, index, disp);
        build::push(
            out,
            Inst::Copy {
                dst,
                src,
                len: bytes as u32,
                apart: r.apart,
            },
        );
    }
}

/// Ends `block` with a loop whose counter goes from `first` by `step` to 0, and which then goes to
/// `next`.
fn pieces(out: &mut Func, block: Label, r: &Ranges, first: i32, step: i32, disp: i32, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Looped out.old out.new block.id
            (view_of r.now)
            (of_z w64 first)
            (of_z w64 step)
            disp next.id
    }
{
    let reg = build::fresh(out, Class::Int);
    let body = build::label(out);
    let src = imm(word::unsigned(first as i64));
    build::push(out, Inst::Move { dst: reg, src });
    build::end(out, block, Term::Jump { to: body });
    build::start(out, body);
    let scale = Scale::X1;
    part(out, r, Index::Scaled { reg, scale }, disp, PIECE);
    let by = imm(word::unsigned(step as i64));
    bin_to(out, BinOp::Add, Size::S64, reg, reg, by);
    branch(out, body, test(Cond::Ne, reg, imm(0)), body, next);
}

fn upwards(out: &mut Func, block: Label, r: &Ranges, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Fair r.now }
    ensures { Sized out.new × Upped out.old out.new block.id (view_of r.now) next.id }
{
    let tail = build::label(out);
    pieces(out, block, r, -r.whole, PIECE, r.whole, tail);
    build::start(out, tail);
    part(out, r, Index::None, r.whole, r.rest);
    build::end(out, tail, Term::Jump { to: next });
}

fn downwards(out: &mut Func, block: Label, r: &Ranges, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Fair r.now }
    ensures { Sized out.new × Downed out.old out.new block.id (view_of r.now) next.id }
{
    part(out, r, Index::None, r.whole, r.rest);
    pieces(out, block, r, r.whole, -PIECE, -PIECE, next);
}

/// Ends `block`, and returns the open block in which the code after the copy continues. The
/// length is below 2^31. Ranges that may overlap are copied upwards where `dst` is at or below
/// `src` and else downwards, so that no byte is written before it is read.
fn long(out: &mut Func, block: Label, dst: Addr, src: Addr, len: u32, apart: bool) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (128 < len)
        × (len < 2147483648)
    }
    ensures sized_begun { Sized out.new × (result.id < BLOCKS) × Begun out.new result.id }
    ensures expands {
        Expands out.old out.new block.id result.id (plain (Inst.Copy dst src len apart))
    }
{
    let to = address(out, dst);
    let from = address(out, src);
    let r = Ranges {
        dst: to,
        src: from,
        whole: len as i32 - len as i32 % PIECE,
        rest: len as i32 % PIECE,
        apart,
    };
    let next = build::label(out);
    if apart {
        upwards(out, block, &r, next);
    } else {
        let up = build::label(out);
        let down = build::label(out);
        let lower = test(Cond::Ule, to, Operand::Reg { reg: from });
        branch(out, block, lower, up, down);
        build::start(out, up);
        upwards(out, up, &r, next);
        build::start(out, down);
        downwards(out, down, &r, next);
    }
    build::start(out, next);
    next
}

/// The longest copy that selection takes.
fn most(apart: bool) -> u32
    ensures { 128 ≤ result }
{
    if apart { MAX_APART_COPY } else { MAX_LONG_COPY }
}

/// Returns the open block in which the code after the copy continues.
pub fn expand(out: &mut Func, block: Label, dst: Addr, src: Addr, len: u32, apart: bool) -> Label
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures sized_begun { Sized out.new × (result.id < BLOCKS) × Begun out.new result.id }
    ensures expands {
        Expands out.old out.new block.id result.id (plain (Inst.Copy dst src len apart))
    }
{
    if len > most(apart) && len <= i32::MAX as u32 {
        return long(out, block, dst, src, len, apart);
    }
    if len > 0 {
        build::push(
            out,
            Inst::Copy {
                dst,
                src,
                len,
                apart,
            },
        );
    }
    block
}
