//===-- Implementation using the __builtin_XXX_inline ---------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! A jump into a loop that only copies or fills, an element a turn. Where enough bytes are to go,
//! the jump does all of it: a fill by `fills`, and a copy whose two ranges lie apart in pieces of
//! up to 16 bytes.

ghost { from Rattle.expand.specs.View use loop_of, made_of, span_of };
ghost { from Rattle.expand_theory.specs.Lemmas.Bulk.Leap use AtBegin, fewest, scaled };
ghost {
  from Rattle.expand_theory.specs.Lemmas.Bulk.Wide use
    Copying, Filling, Long, Short, Two, at_reg, past, piece, small
};
ghost {
  from Rattle.expand_theory.specs.Lemmas.Bulk.Widening use
    Far, Left, Opened, Pieced, Prepared, Reloads, Spreads
};
ghost { from Rattle.expand_theory.specs.Running use Begun, Closing, Into, LeavesIn, Lines };
ghost { from Rattle.expand_theory.specs.Turning use renamed };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Graph use jump };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use Inst };

use crate::emit::{bin, bin_to, branch, has_room, into_new, test};
use crate::fills::Fill;
use crate::known::MAX_BYTES;
use crate::sites::{is_beside_move, is_past_gap};
use crate::turns::{Loop, Source};
use crate::{fills, turns};
use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneSet, Operand, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::word;

/// The bytes that one vector register moves.
const PIECE: u64 = 16;

/// A byte times this is a word of eight copies of that byte.
pub const ONES: u64 = 0x0101_0101_0101_0101;

/// The registers that say where the pieces go. `last` is `len - 16`, and `done` starts at 0.
#[derive(Drop)]
struct Span {
    end: Reg,
    to: Reg,
    len: Reg,
    last: Reg,
    done: Reg,
}

/// The machine's operations, and the length that a fill probably has, or 0 if unknown.
#[derive(Drop)]
pub struct Means<'a> {
    pub set: &'a LaneSet,
    pub expected: u32,
}

/// What a piece is made of: the bytes from an address, or a word of eight equal bytes.
#[derive(Clone, Copy)]
enum Made {
    Copied { from: Reg },
    Filled { word: Reg },
}

pub fn past(base: Reg, by: Reg, disp: i32) -> Addr
    ensures { result ≡ past base by disp }
{
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled {
            reg: by,
            scale: Scale::X1,
        },
        disp,
    }
}

pub fn at(base: Reg) -> Addr
    ensures { result ≡ at_reg base }
{
    Addr {
        base: Base::Reg { reg: base },
        index: Index::None,
        disp: 0,
    }
}

fn piece(out: &mut Func, to: Reg, by: Reg, from: Reg)
    requires { Sized out.old }
    ensures { Sized out.new × Lines out.old out.new (piece to by from []) }
{
    let copy = Inst::Copy {
        dst: past(to, by, 0),
        src: past(from, by, 0),
        len: PIECE as u32,
        apart: true,
    };
    build::push(out, copy);
}

/// A piece as long as a word of width `w`.
fn small(out: &mut Func, to: Reg, by: Reg, from: Reg, w: Width)
    requires { Sized out.old }
    ensures { Sized out.new × Lines out.old out.new (small to by from w ∷ []) }
{
    let copy = Inst::Copy {
        dst: past(to, by, 0),
        src: past(from, by, 0),
        len: word::bytes(w),
        apart: true,
    };
    build::push(out, copy);
}

/// The address at the turn that comes first.
fn first_address(out: &mut Func, l: &Loop, addr: Addr) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new
        × Into out.old out.new (Inst.Lea result (renamed addr l.now.at l.now.phi)) result
    }
{
    let dst = build::fresh(out, Class::Int);
    let addr = turns::renamed(addr, l.at, l.phi);
    build::push(out, Inst::Lea { dst, addr });
    dst
}

/// The bytes of `count` elements of width `w`, by a move or a shift, since no later pass simplifies
/// a multiplication.
fn bytes_of(out: &mut Func, count: Reg, w: Width) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (scaled w result count) result }
{
    match w {
        Width::W8 => into_new(out, reg(count)),
        Width::W16 => bin(out, BinOp::Shl, Size::S64, count, imm(1)),
        Width::W32 => bin(out, BinOp::Shl, Size::S64, count, imm(2)),
        Width::W64 => bin(out, BinOp::Shl, Size::S64, count, imm(3)),
    }
}

/// Ends `block`, which goes on to `wide` where a - b is `len` or more, and else to the loop.
fn if_far(out: &mut Func, block: Label, a: Reg, b: Reg, len: Reg, wide: Label, l: &Loop)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Far (loop_of l.now) out.old.nregs a b len wide.id)
    }
{
    let gap = bin(out, BinOp::Sub, Size::S64, a, reg(b));
    branch(out, block, test(Cond::Uge, gap, reg(len)), wide, l.head);
}

/// Ends `block`, from which `wide` is reached where the pieces may be written.
fn prepare(out: &mut Func, block: Label, to: Reg, len: Reg, wide: Label, l: &Loop) -> Made
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Prepared (loop_of l.now) out.old.nregs out.new.nregs to len wide.id (made_of result))
    }
{
    match l.source {
        Source::Loaded { from: addr, .. } => {
            let from = first_address(out, l, addr);
            let second = build::label(out);
            if_far(out, block, to, from, len, second, l);
            build::start(out, second);
            if_far(out, second, from, to, len, wide, l);
            Made::Copied { from }
        }
        Source::Byte { value } => {
            let whole = into_new(out, value);
            let byte = bin(out, BinOp::And, Size::S64, whole, imm(0xff));
            spread(out, block, byte, wide)
        }
        Source::Reread { from, .. } => {
            let byte = load_byte(out, from);
            spread(out, block, byte, wide)
        }
    }
}

/// Ends `block` with a jump to `wide`. Returns a word that holds `byte` eight times.
fn spread(out: &mut Func, block: Label, byte: Reg, wide: Label) -> Made
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures { Sized out.new × Spreads out.old out.new block.id byte wide (made_of result) }
{
    let ones = into_new(out, imm(ONES));
    let word = bin(out, BinOp::Mul, Size::S64, byte, reg(ones));
    build::end(out, block, Term::Jump { to: wide });
    Made::Filled { word }
}

fn load_byte(out: &mut Func, addr: Addr) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (Inst.Load Width.W8 result addr) result }
{
    let w = Width::W8;
    let dst = build::fresh(out, Class::Int);
    build::push(out, Inst::Load { w, dst, addr });
    dst
}

/// If the loop loads, gives its register the last element, read back from where a piece wrote it.
fn reload(out: &mut Func, l: &Loop)
    requires { Sized out.old }
    ensures { Sized out.new × Lines out.old out.new (Reloads (loop_of l.now)) }
{
    let w = l.w;
    let addr = l.to;
    match l.source {
        Source::Loaded { loaded: dst, .. } => build::push(out, Inst::Load { w, dst, addr }),
        Source::Reread { loaded: dst, .. } => build::push(out, Inst::Load { w, dst, addr }),
        Source::Byte { .. } => {}
    }
}

/// Leaves the loop's registers as its last turn does.
fn leave(out: &mut Func, block: Label, end: Reg, l: &Loop)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures { Sized out.new × Closing out.old out.new block.id (Left (loop_of l.now) end) }
{
    bin_to(out, BinOp::Sub, Size::S64, l.at, end, imm(1));
    reload(out, l);
    bin_to(out, BinOp::Add, Size::S64, l.sum, l.at, imm(1));
    let dst = l.phi;
    let src = reg(l.sum);
    build::push(out, Inst::Move { dst, src });
    build::end(out, block, Term::Jump { to: l.exit });
}

/// Ends `block` with a piece at each end of a range that two pieces of width `w` cover.
fn two(out: &mut Func, block: Label, s: &Span, from: Reg, w: Width, l: &Loop)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Two (loop_of l.now) out.old.nregs (span_of s.now) from w)
    }
{
    small(out, s.to, s.done, from, w);
    let last = bin(
        out,
        BinOp::Sub,
        Size::S64,
        s.len,
        imm(word::bytes(w) as u64),
    );
    small(out, s.to, last, from, w);
    leave(out, block, s.end, l);
}

/// Ends `block` with the pieces of a range of 4 to 15 bytes.
fn short(out: &mut Func, block: Label, s: &Span, from: Reg, l: &Loop)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Short (loop_of l.now) out.old.nregs (span_of s.now) from)
    }
{
    let four = build::label(out);
    let eight = build::label(out);
    branch(out, block, test(Cond::Uge, s.len, imm(8)), eight, four);
    build::start(out, eight);
    two(out, eight, s, from, Width::W64, l);
    build::start(out, four);
    two(out, four, s, from, Width::W32, l);
}

/// Ends `block`, which repeats, with pieces of 16 bytes. The last one ends with the range, and may
/// repeat some bytes.
fn long(out: &mut Func, block: Label, s: &Span, from: Reg, l: &Loop)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Long (loop_of l.now) (span_of s.now) from block.id)
    }
{
    let tail = build::label(out);
    piece(out, s.to, s.done, from);
    bin_to(out, BinOp::Add, Size::S64, s.done, s.done, imm(PIECE));
    branch(
        out,
        block,
        test(Cond::Ult, s.done, reg(s.last)),
        block,
        tail,
    );
    build::start(out, tail);
    piece(out, s.to, s.last, from);
    leave(out, tail, s.end, l);
}

/// Ends `block` with the pieces of a range of 4 bytes or more, and with `big` of 16 or more.
fn copy_by_length(out: &mut Func, block: Label, s: &Span, from: Reg, big: bool, l: &Loop)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Copying (loop_of l.now) out.old.nregs (span_of s.now) from big block.id)
    }
{
    if big {
        long(out, block, s, from, l);
        return;
    }
    let few = build::label(out);
    let many = build::label(out);
    branch(out, block, test(Cond::Uge, s.len, imm(PIECE)), many, few);
    build::start(out, many);
    long(out, many, s, from, l);
    build::start(out, few);
    short(out, few, s, from, l);
}

/// Ends `block` with a fill of 4 bytes or more, and with `big` of 16 or more.
fn fill(out: &mut Func, block: Label, s: &Span, word: Reg, big: bool, l: &Loop, m: &Means)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Filling (loop_of l.now) out.old.nregs (span_of s.now) word big)
    }
{
    let f = Fill {
        to: s.to,
        word: reg(word),
        len: s.len,
    };
    let least = if big { 16 } else { 4 };
    let after = build::label(out);
    fills::spell_for(out, block, f, least, m.expected, m.set, after);
    build::start(out, after);
    leave(out, after, s.end, l);
}

/// Ends `block` with the pieces where they may be written, and else with the loop.
fn pieces(out: &mut Func, block: Label, end: Reg, count: Reg, big: bool, l: &Loop, m: &Means)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Pieced (loop_of l.now) out.old.nregs end count big)
    }
{
    let to = first_address(out, l, l.to);
    let len = bytes_of(out, count, l.w);
    let last = bin(out, BinOp::Sub, Size::S64, len, imm(PIECE));
    let done = into_new(out, imm(0));
    let ready = build::label(out);
    let made = prepare(out, block, to, len, ready, l);
    build::start(out, ready);
    let span = Span {
        end,
        to,
        len,
        last,
        done,
    };
    match made {
        Made::Copied { from } => copy_by_length(out, ready, &span, from, big, l),
        Made::Filled { word } => fill(out, ready, &span, word, big, l, m),
    }
}

/// The fewest elements that are worth the tests. Only bytes go below 16 bytes, so only a loop of
/// bytes reaches `short`.
fn least(w: Width) -> u64
    ensures { result ≡ fewest w }
{
    match w {
        Width::W8 => 4,
        Width::W16 => 8,
        Width::W32 => 4,
        Width::W64 => 2,
    }
}

/// Ends `block`. Goes to the pieces where enough elements are to go and `phi` is below `end`, and
/// else to the loop.
fn widen(out: &mut Func, block: Label, l: &Loop, m: &Means)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new × Closing out.old out.new block.id (Opened (loop_of l.now) out.old.nregs)
    }
{
    let end = into_new(out, l.end);
    let count = bin(out, BinOp::Sub, Size::S64, end, reg(l.phi));
    let enough = test(Cond::Uge, count, imm(least(l.w)));
    let ready = build::label(out);
    let ordered = build::label(out);
    branch(out, block, enough, ordered, l.head);
    build::start(out, ordered);
    branch(
        out,
        ordered,
        test(Cond::Ult, l.phi, reg(end)),
        ready,
        l.head,
    );
    build::start(out, ready);
    pieces(out, ready, end, count, l.w != Width::W8, l, m);
}

/// Ends `block`, which goes to the loop. Where the counter is `start` there are `len` bytes to
/// copy, and one line copies them. It reads every byte before it writes any, so a destination that
/// starts within the source goes to the loop.
pub fn in_one_line(out: &mut Func, block: Label, from: Addr, start: u64, len: u32, l: &Loop)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (AtBegin (loop_of l.now) out.old.nregs from start len)
    }
{
    let begun = build::label(out);
    branch(out, block, test(Cond::Eq, l.phi, imm(start)), begun, l.head);
    build::start(out, begun);
    let end = into_new(out, l.end);
    let dst = first_address(out, l, l.to);
    let src = first_address(out, l, from);
    let bytes = into_new(out, imm(len as u64));
    let clear = build::label(out);
    if_far(out, begun, dst, src, bytes, clear, l);
    build::start(out, clear);
    build::push(
        out,
        Inst::Copy {
            dst: at(dst),
            src: at(src),
            len,
            apart: false,
        },
    );
    leave(out, clear, end, l);
}

/// Whether the loop takes only what a `Bulk` beside it leaves, or, where it ends at a number, what
/// the `Copy` of `known` leaves. A second way to copy those bytes would add code and gain little.
fn is_remainder(f: &Func, source: Label, l: &Loop) -> bool
    requires { Sized f.now × Shaped f.now }
{
    match (l.source, l.end) {
        (Source::Loaded { .. }, Operand::Imm { bits }) => {
            let most = word::mul(bits, word::bytes(l.w) as u64);
            is_beside_move(f, source, true) || is_past_gap(f, source, most.min(MAX_BYTES))
        }
        (Source::Loaded { .. }, Operand::Reg { .. }) => is_beside_move(f, source, false),
        _ => false,
    }
}

/// Ends `block` with a jump to `to`. It is the last part of the block `source` of `f`.
pub fn jump(f: &Func, out: &mut Func, source: Label, block: Label, to: Label, m: &Means)
    requires {
        Sized f.now
        × Shaped f.now
        × (to.id < f.now.nblocks)
        × Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
    }
    ensures { Sized out.new × LeavesIn f.now out.old out.new block.id (jump to.id) }
{
    if !has_room(out) {
        build::end(out, block, Term::Jump { to });
        return;
    }
    match turns::find(f, to) {
        Some(found) if !is_remainder(f, source, &found) => widen(out, block, &found, m),
        _ => build::end(out, block, Term::Jump { to }),
    }
}
