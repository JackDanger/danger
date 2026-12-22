// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The top bits of masks.

pub mod any;

ghost { from Rattle.simplify.specs.Walk.Reading use lanes_word };
ghost { from Rattle.simplify.specs.Walk.Told use Both as Both_, Live, Valued, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Tops use
    AlwaysMet, FlipsOf, IsMask, LineIn, OppositeIf, SignsFrom
};
ghost { from Rattle.simplify.specs.Walk.Told.Units use SameIf };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known;
use crate::values::known::Known;
use crate::walk::arith;
use crate::walk::lanes::choosing::masks::{AND_NOT, defined};
use crate::walk::lanes::{Line, is_test, written};
use crate::walk::state::{Dest, Walk};
use machine::{Size, Width};
use mid::{BinOp, Cond, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, same};
use shallow::Descent;
use support::word;

const TOPS: LaneOp = LaneOp::Vector { op: VectorOp::Tops };

/// How many operations on bits may lie above the tests that make a mask.
const MAX_DEPTH: u32 = 6;

const ROOM: usize = MAX_DEPTH as usize + 1;

/// The top bits of two words have a bit for each lane, and no more.
pub fn known_of(line: Line) -> Option<Known>
    ensures { AlwaysMet line result }
{
    if !lanes::same(line.op, TOPS) {
        return None;
    }
    Some(known::range(0, any::none_of(line.w, false)))
}

/// Whether the word is known, with each lane all ones or 0.
fn is_known_mask(w: &Walk, word: Operand, width: Width) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { T result → IsMask w.now word width }
{
    let k = w.t.values.known_of(word);
    let low_bits = k.lo & lanes::units(width);
    k.is_exact() && k.lo == word::mul(low_bits, word::mask(width))
}

/// Whether each lane of the word is all ones or 0.
pub fn is_mask(w: &Walk, word: Operand, width: Width) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { T result → IsMask w.now word width }
{
    let mut parts = Descent::<_, ROOM>::new(word, MAX_DEPTH);
    while let Some((part, depth)) = parts.next() {
        if is_known_mask(w, part, width) {
            continue;
        }
        let Some(line) = defined(w, part) else {
            return false;
        };
        match line.op {
            LaneOp::Each {
                op: BinOp::And | BinOp::Or | BinOp::Xor,
            } if depth > 0 => parts.enter_both(line.lhs, line.rhs),
            LaneOp::Vector {
                op: VectorOp::AndNot,
            } if depth > 0 => parts.enter_both(line.lhs, line.rhs),
            LaneOp::Vector { op: VectorOp::Sar }
                if line.w == width && same(line.rhs, imm(word::bits(width) as u64 - 1)) => {}
            _ if line.w == width && is_test(line.op, width) => {}
            _ => return false,
        }
    }
    true
}

/// The word, if the mask tests the top bit of each of its lanes.
fn tested_for_sign(w: &Walk, mask: Operand, width: Width) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) mask }
    ensures { SignsFrom w.now mask width result }
{
    let Some(test) = defined(w, mask) else {
        return None;
    };
    if test.w != width {
        return None;
    }
    let below = w.t.values.known_of(test.rhs);
    let top = lanes::units(width) << (word::bits(width) - 1);
    if lanes::same(test.op, LaneOp::Test { cond: Cond::Uge })
        && below.is_exact()
        && below.lo == top
    {
        return Some(test.lhs);
    }
    let above = w.t.values.known_of(test.lhs);
    if lanes::same(test.op, LaneOp::Test { cond: Cond::Sgt }) && above.is_exact() && above.lo == 0 {
        return Some(test.rhs);
    }
    None
}

/// The top bits of masks that test top bits are those of the words themselves.
pub fn of_signs(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, TOPS) {
        return None;
    }
    let Some(lhs) = tested_for_sign(w, line.lhs, line.w) else {
        return None;
    };
    let Some(rhs) = tested_for_sign(w, line.rhs, line.w) else {
        return None;
    };
    Some(Line {
        op: TOPS,
        w: line.w,
        lhs,
        rhs,
    })
}

/// The word, if the operand is that word with the top bit of each lane changed.
fn flipped_from(w: &Walk, word: Operand, width: Width) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { FlipsOf w.now word width result }
{
    let Some(flip) = defined(w, word) else {
        return None;
    };
    let by = w.t.values.known_of(flip.rhs);
    if !by.is_exact() {
        return None;
    }
    if lanes::same(flip.op, AND_NOT) && by.lo == u64::MAX {
        return Some(flip.lhs);
    }
    if !lanes::same(flip.op, LaneOp::Each { op: BinOp::Xor }) {
        return None;
    }
    if by.lo == lanes::units(width) << (word::bits(width) - 1) {
        return Some(flip.lhs);
    }
    if by.lo == u64::MAX {
        return Some(flip.lhs);
    }
    None
}

/// The same, also where a mask tests the top bits of the changed word.
fn flipped_behind(w: &Walk, word: Operand, width: Width) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { FlipsOf w.now word width result }
{
    match tested_for_sign(w, word, width) {
        Some(tested) => flipped_from(w, tested, width),
        None => flipped_from(w, word, width),
    }
}

/// The line that gives the opposite top bits, if both words had theirs changed.
pub fn opposite(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { OppositeIf w.now line result }
{
    if !lanes::same(line.op, TOPS) {
        return None;
    }
    let Some(lhs) = flipped_behind(w, line.lhs, line.w) else {
        return None;
    };
    let Some(rhs) = flipped_behind(w, line.rhs, line.w) else {
        return None;
    };
    Some(Line {
        op: TOPS,
        w: line.w,
        lhs,
        rhs,
    })
}

/// Changes the bits in a general register, which needs no constant from memory.
pub fn negated(w: &mut Walk, dst: Reg, _line: Line, other: Line) -> Operand
    requires {
        WalkOk w.old × (dst.id < (out_of w.old).nregs) × OppositeIf w.old _line (Option.some other)
    }
    ensures {
        Valued w.old w.new (Dest.Reg dst) (Both_ _line.lhs _line.rhs) (lanes_word _line) result
    }
{
    let tops = any::tops_in(w, other.w, other.lhs, other.rhs);
    let all = any::none_of(other.w, false);
    arith::bin(
        w,
        Dest::Reg { reg: dst },
        BinOp::Xor,
        Size::S64,
        tops,
        imm(all),
    )
}

pub fn fresh(w: &mut Walk, op: LaneOp, width: Width, lhs: Operand, rhs: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) lhs × Live (out_of w.old) rhs }
    ensures {
        LineIn w.old w.new Dest.Fresh (record { op = op; w = width; lhs = lhs; rhs = rhs }) result
    }
{
    let line = Line {
        op,
        w: width,
        lhs,
        rhs,
    };
    written(w, Dest::Fresh, line)
}
