//===-- Memmove implementation for x86_64 -----------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! A copy whose length is in a register, and whose ranges may meet. It loads a piece at each end,
//! and stores both last. Where they leave a gap, one loop moves the rest in between.

ghost { from Rattle.expand.specs.View use Walks as Fair, ends_of, move_of };
ghost {
  from Rattle.expand_theory.specs.Lemmas.Moves.Stated use
    Between, Holding, Moves, MovesBy, Putting, Starting
};
ghost { from Rattle.expand_theory.specs.Running use Begun, Closing, Expands, Into };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use BinOp, Inst, Operand, Work };

use crate::bulk::{at, past};
use crate::emit::{bin, bin_to, branch, test};
use crate::parted::{load_pieces, store_pieces};
use ids::{Class, Label};
use machine::Size;
use mid::{BinOp, Cond, Func, Inst, Lengths, Operand, Reg, Term, Test, Work};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::word;

/// The bytes that a vector register holds.
pub const VECTOR: u32 = 16;

/// The pieces of a copy have at least this many bytes, where it is that long.
pub const NARROWEST: u32 = 4;

/// Where the bytes go, where they come from, and how many they are.
#[derive(Clone, Copy)]
pub struct Move {
    pub to: Reg,
    pub from: Reg,
    pub len: Reg,
}

/// The registers from `head` on hold the first bytes, and those from `tail` on the bytes from
/// `last` to the end.
#[derive(Clone, Copy)]
struct Ends {
    last: Reg,
    head: Reg,
    tail: Reg,
}

/// How the loop goes. A turn moves `piece` bytes, up or down as `work` says or a test finds. Going
/// up, the pieces start at a multiple of `up` in the destination, and going down at a multiple of
/// `down`. The copy moves `most` bytes at most.
#[derive(Clone, Copy)]
struct Gait {
    piece: u32,
    up: u64,
    down: u64,
    work: Work,
    most: u64,
}

/// A turn moves 64 bytes, and going up starts at a multiple of the widest vector.
fn gait_for(work: Work, most: u64) -> Gait
    ensures { Fair result × (result.work ≡ work) × (result.most ≡ most) }
{
    Gait {
        piece: 64,
        up: 32,
        down: 32,
        work,
        most,
    }
}

fn next_reg(out: &Func) -> Reg
    requires { Sized out.now }
    ensures { result.id ≡ out.now.nregs }
{
    Reg {
        id: out.nregs as u32,
    }
}

/// Loads `bytes` bytes at each end.
fn hold(out: &mut Func, m: Move, bytes: u32) -> Ends
    requires { Sized out.old × (bytes ≤ 128) }
    ensures {
        Sized out.new
        × (result.head.id ≤ REGS)
        × (result.tail.id ≤ REGS)
        × Holding out.old out.new (move_of m) (ends_of result) bytes
    }
{
    let last = bin(out, BinOp::Sub, Size::S64, m.len, imm(bytes as u64));
    let head = next_reg(out);
    load_pieces(out, at(m.from), bytes, bytes >= VECTOR);
    let tail = next_reg(out);
    load_pieces(out, past(m.from, last, 0), bytes, bytes >= VECTOR);
    Ends { last, head, tail }
}

/// Ends `block` with the stores of both ends.
fn put(out: &mut Func, block: Label, m: Move, e: Ends, bytes: u32, next: Label)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × (bytes ≤ 128)
        × (e.head.id ≤ REGS)
        × (e.tail.id ≤ REGS)
        × Begun out.old block.id
    }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Putting (move_of m) (ends_of e) bytes next.id)
    }
{
    store_pieces(out, at(m.to), bytes, e.head);
    store_pieces(out, past(m.to, e.last, 0), bytes, e.tail);
    build::end(out, block, Term::Jump { to: next });
}

/// Ends `block` with a copy that two pieces of `bytes` bytes cover.
fn two(out: &mut Func, block: Label, m: Move, bytes: u32, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × (bytes ≤ 128) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Moves (move_of m) out.old.nregs bytes (2 * bytes) next.id)
    }
{
    let e = hold(out, m, bytes);
    put(out, block, m, e, bytes, next);
}

pub fn less(out: &mut Func, lhs: Operand, by: Reg) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new
        × Into out.old out.new (Inst.Bin BinOp.Sub Size.S64 result lhs (Operand.Reg by)) result
    }
{
    let dst = build::fresh(out, Class::Int);
    let line = Inst::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        dst,
        lhs,
        rhs: reg(by),
    };
    build::push(out, line);
    dst
}

fn pick(out: &mut Func, test: Test, yes: Operand, no: Operand) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (Inst.Select test result yes no) result }
{
    let dst = build::fresh(out, Class::Int);
    build::push(out, Inst::Select { test, dst, yes, no });
    dst
}

/// Where the first piece starts, and how far the next one lies from it.
#[derive(Clone, Copy)]
struct Start {
    done: Reg,
    step: Operand,
}

fn start_up(out: &mut Func, m: Move, last: Reg, g: Gait) -> Start
    requires { Sized out.old × Fair g }
    ensures {
        Sized out.new
        × Starting Work.Up out.old out.new (move_of m) last g.piece result.done result.step
    }
{
    let step = imm(g.piece as u64);
    let past_up = bin(out, BinOp::And, Size::S64, m.to, imm(g.up - 1));
    let done = less(out, step, past_up);
    Start { done, step }
}

fn start_down(out: &mut Func, m: Move, last: Reg, g: Gait) -> Start
    requires { Sized out.old × Fair g }
    ensures {
        Sized out.new
        × Starting Work.Down out.old out.new (move_of m) last g.piece result.done result.step
    }
{
    let to_last = bin(out, BinOp::Add, Size::S64, m.to, reg(last));
    let past_down = bin(out, BinOp::And, Size::S64, to_last, imm(g.down - 1));
    let aligned = bin(out, BinOp::Sub, Size::S64, last, reg(past_down));
    let done = bin(out, BinOp::Sub, Size::S64, aligned, imm(g.down));
    let step = imm(word::neg(g.piece as u64));
    Start { done, step }
}

fn start_of(out: &mut Func, m: Move, last: Reg, g: Gait) -> Start
    requires { Sized out.old × Fair g }
    ensures {
        Sized out.new
        × Starting g.work out.old out.new (move_of m) last g.piece result.done result.step
    }
{
    match g.work {
        Work::Up => start_up(out, m, last, g),
        Work::Down => start_down(out, m, last, g),
        Work::Move => start_either(out, m, last, g),
    }
}

/// The loop goes up, unless the destination starts within the source.
fn start_either(out: &mut Func, m: Move, last: Reg, g: Gait) -> Start
    requires { Sized out.old × Fair g }
    ensures {
        Sized out.new
        × Starting Work.Move out.old out.new (move_of m) last g.piece result.done result.step
    }
{
    let piece = imm(g.piece as u64);
    let past_up = bin(out, BinOp::And, Size::S64, m.to, imm(g.up - 1));
    let up = less(out, piece, past_up);
    let to_last = bin(out, BinOp::Add, Size::S64, m.to, reg(last));
    let past_down = bin(out, BinOp::And, Size::S64, to_last, imm(g.down - 1));
    let aligned = bin(out, BinOp::Sub, Size::S64, last, reg(past_down));
    let down = bin(out, BinOp::Sub, Size::S64, aligned, imm(g.down));
    let gap = bin(out, BinOp::Sub, Size::S64, m.to, reg(m.from));
    let rises = test(Cond::Uge, gap, reg(m.len));
    let done = pick(out, rises, reg(up), reg(down));
    let step = pick(out, rises, piece, imm(word::neg(g.piece as u64)));
    Start {
        done,
        step: reg(step),
    }
}

/// Ends `block` with the loop, whose pieces reach from the first piece of the copy to `last`.
fn between(out: &mut Func, block: Label, m: Move, last: Reg, g: Gait, after: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Fair g }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Between g.work (move_of m) out.old.nregs last g.piece after.id)
    }
{
    let Start { done, step } = start_of(out, m, last, g);
    let top = build::label(out);
    build::end(out, block, Term::Jump { to: top });
    build::start(out, top);
    let copy = Inst::Copy {
        dst: past(m.to, done, 0),
        src: past(m.from, done, 0),
        len: g.piece,
        apart: false,
    };
    build::push(out, copy);
    bin_to(out, BinOp::Add, Size::S64, done, done, step);
    branch(out, top, test(Cond::Ult, done, reg(last)), top, after);
}

/// Ends `block` with a copy of a piece or more.
fn long(out: &mut Func, block: Label, m: Move, g: Gait, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Fair g }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (MovesBy g.work (move_of m) out.old.nregs g.piece (2 ^ 64) next.id)
    }
{
    let e = hold(out, m, g.piece);
    let after = build::label(out);
    let rest = build::label(out);
    let gapped = test(Cond::Ugt, m.len, imm(2 * g.piece as u64));
    branch(out, block, gapped, rest, after);
    build::start(out, rest);
    between(out, rest, m, e.last, g, after);
    build::start(out, after);
    put(out, after, m, e, g.piece, next);
}

/// Ends `block` with a copy of a piece or more, and without the loop where `g.most` needs none.
fn long_within(out: &mut Func, block: Label, m: Move, g: Gait, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Fair g }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (MovesBy g.work (move_of m) out.old.nregs g.piece g.most next.id)
    }
{
    if g.most <= 2 * g.piece as u64 {
        return two(out, block, m, g.piece, next);
    }
    long(out, block, m, g, next);
}

/// Ends `block` with a copy of `bytes` bytes or more, where that is a vector or more.
fn wide(out: &mut Func, mut block: Label, m: Move, mut bytes: u32, g: Gait, next: Label)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × Fair g
        × (16 ≤ bytes)
        × (bytes < g.piece)
    }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (MovesBy g.work (move_of m) out.old.nregs bytes g.most next.id)
    }
{
    'sizes: while bytes < g.piece {
        if g.most <= 2 * bytes as u64 {
            return two(out, block, m, bytes, next);
        }
        let more = build::label(out);
        let few = build::label(out);
        let covered = test(Cond::Ule, m.len, imm(2 * bytes as u64));
        branch(out, block, covered, few, more);
        build::start(out, few);
        two(out, few, m, bytes, next);
        build::start(out, more);
        block = more;
        bytes *= 2;
    }
    long_within(out, block, m, g, next);
}

/// Ends `block` with a copy of 4 to 16 bytes.
fn narrow(out: &mut Func, block: Label, m: Move, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Moves (move_of m) out.old.nregs 4 16 next.id)
    }
{
    let eight = build::label(out);
    let four = build::label(out);
    branch(out, block, test(Cond::Ule, m.len, imm(7)), four, eight);
    build::start(out, four);
    two(out, four, m, NARROWEST, next);
    build::start(out, eight);
    two(out, eight, m, 2 * NARROWEST, next);
}

/// Ends `block` with a copy of at most 3 bytes: none, or two pieces of 1 or of 2.
fn tiny(out: &mut Func, block: Label, m: Move, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Moves (move_of m) out.old.nregs 0 3 next.id)
    }
{
    let some = build::label(out);
    let none = build::label(out);
    branch(out, block, test(Cond::Ule, m.len, imm(0)), none, some);
    build::start(out, none);
    build::end(out, none, Term::Jump { to: next });
    build::start(out, some);
    let pairs = build::label(out);
    let one = build::label(out);
    branch(out, some, test(Cond::Ule, m.len, imm(1)), one, pairs);
    build::start(out, one);
    two(out, one, m, 1, next);
    build::start(out, pairs);
    two(out, pairs, m, 2, next);
}

/// Ends `block` with a copy of at most 16 bytes.
fn short(out: &mut Func, block: Label, m: Move, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Moves (move_of m) out.old.nregs 0 16 next.id)
    }
{
    let more = build::label(out);
    let few = build::label(out);
    branch(out, block, test(Cond::Ule, m.len, imm(3)), few, more);
    build::start(out, few);
    tiny(out, few, m, next);
    build::start(out, more);
    narrow(out, more, m, next);
}

/// Ends `block` with a copy of `least` to 16 bytes.
fn in_vector(out: &mut Func, block: Label, m: Move, least: u32, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Moves (move_of m) out.old.nregs least 16 next.id)
    }
{
    if least < NARROWEST {
        short(out, block, m, next);
    } else {
        narrow(out, block, m, next);
    }
}

/// Ends `block` with a copy of `least` bytes or more, where that is under 16.
fn any(out: &mut Func, block: Label, m: Move, least: u32, g: Gait, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Fair g }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (MovesBy g.work (move_of m) out.old.nregs least g.most next.id)
    }
{
    let most = if least < NARROWEST {
        VECTOR
    } else {
        VECTOR - 1
    };
    if g.most <= most as u64 {
        return in_vector(out, block, m, least, next);
    }
    let more = build::label(out);
    let few = build::label(out);
    branch(
        out,
        block,
        test(Cond::Ule, m.len, imm(most as u64)),
        few,
        more,
    );
    build::start(out, few);
    in_vector(out, few, m, least, next);
    build::start(out, more);
    wide(out, more, m, VECTOR, g, next);
}

/// Ends `block` with the ways that a copy of `within.least` bytes or more can take.
fn from_least(out: &mut Func, block: Label, m: Move, within: Lengths, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (MovesBy within.work (move_of m) out.old.nregs within.least within.most next.id)
    }
{
    let g = gait_for(within.work, within.most);
    let least = within.least;
    if least >= g.piece {
        return long_within(out, block, m, g, next);
    }
    if least >= 2 * VECTOR {
        return wide(out, block, m, 2 * VECTOR, g, next);
    }
    if least >= VECTOR {
        return wide(out, block, m, VECTOR, g, next);
    }
    any(out, block, m, least, g, next);
}

/// Ends `block`, and returns the open block in which the code after the copy continues.
pub fn spell(out: &mut Func, block: Label, m: Move, within: Lengths) -> Label
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures sized_begun { Sized out.new × (result.id < BLOCKS) × Begun out.new result.id }
    ensures expands {
        Expands out.old out.new block.id result.id (plain (Inst.Bulk m.to m.from m.len within))
    }
{
    let next = build::label(out);
    from_least(out, block, m, within, next);
    build::start(out, next);
    next
}
