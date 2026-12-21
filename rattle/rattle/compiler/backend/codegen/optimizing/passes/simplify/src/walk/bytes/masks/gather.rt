// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proposes the lines on lanes for a mask: the bytes of each side as words, their tests, and the
//! top bits of those.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.simplify.specs.Rules.Addressing use AddrLive };
ghost {
  from Rattle.simplify.specs.Rules.Flagging use
    Beside, LinkBeside, Proposes, ProposesBoth, Reads, SideOk
};
ghost { from Rattle.simplify.specs.Walk.Lookup use Emits };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bytes };

use crate::values::known;
use crate::walk::bytes::Byte;
use crate::walk::bytes::masks::links::{Link, leaf};
use crate::walk::bytes::masks::places::{lies_at, loaded_from, number, source, step_of};
use crate::walk::bytes::masks::traced::{Bit, Flag, MAX_TESTS, TOP};
use crate::walk::lanes::choosing::tops::fresh;
use crate::walk::lanes::{moved, picks};
use crate::walk::state::{Dest, Walk};
use crate::walk::{arith, memory};
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, BinOp, Cond, Inst, LaneOp, Operand, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use support::word;

const EACH_BYTE: u64 = 0x0101_0101_0101_0101;

const TOPS: LaneOp = LaneOp::Vector { op: VectorOp::Tops };

/// The tests that come after `after` others in each bit of `mask`, as it is or `flipped`.
#[derive(Clone, Copy)]
struct Tests {
    mask: Operand,
    flipped: bool,
    after: u32,
}

impl Tests {
    fn link(self, w: &Walk, nth: u32) -> Option<Link>
        requires { WalkOk w.now × Live (out_of w.now) self.mask × (nth < 64) }
        ensures { LinkBeside w.now self.mask result }
    {
        let bit = Bit {
            word: self.mask,
            nth,
            flipped: self.flipped,
        };
        leaf(w.out, &w.t.values, bit, self.after)
    }
}

/// The left or the `right` sides of the tests for the bits from `first` on, as many as `width` has
/// bytes. With `stepped`, the bytes before an operation with a number.
#[derive(Clone, Copy)]
struct Side {
    of: Tests,
    first: u32,
    width: Width,
    right: bool,
    stepped: bool,
}

impl Side {
    fn tested(self, w: &Walk, k: u32) -> Option<Byte>
        requires { WalkOk w.now × SideOk w.now self × (k < 8) }
        ensures { Beside w.now self.of.mask result }
    {
        let flag = self.of.link(w, self.first + k)?.flag;
        if self.right {
            Some(source(w, flag.rhs))
        } else {
            Some(source(w, flag.lhs))
        }
    }

    fn byte(self, w: &Walk, k: u32) -> Option<Byte>
        requires { WalkOk w.now × SideOk w.now self × (k < 8) }
        ensures { Beside w.now self.of.mask result }
    {
        let byte = self.tested(w, k)?;
        if !self.stepped {
            return Some(byte);
        }
        let step = step_of(w, byte)?;
        Some(source(w, step.of))
    }

    fn numbers(self, w: &Walk) -> Option<u64>
        requires { WalkOk w.now × SideOk w.now self }
    {
        let mut all = 0;
        for k in 0..word::bytes(self.width) {
            let byte = self.byte(w, k)?;
            all |= number(w, byte)? << (8 * k);
        }
        Some(all)
    }

    /// Whether memory holds the bytes in a row from `start` on.
    fn lies_from(self, w: &Walk, start: Addr) -> bool
        requires { WalkOk w.now × SideOk w.now self }
        ensures { T result → (k : ℕ) → k < bytes (width self.width) → Reads w.now start k }
    {
        for k in 0..word::bytes(self.width) {
            let Some(byte) = self.byte(w, k) else {
                return false;
            };
            if !lies_at(w, byte, start, k) {
                return false;
            }
        }
        true
    }

    fn loaded(self, w: &mut Walk, start: Addr) -> Option<Operand>
        requires { WalkOk w.old × SideOk w.old self × AddrLive (out_of w.old) start }
        ensures { Proposes w.old w.new self.of.mask result }
    {
        if !self.lies_from(w, start) {
            return None;
        }
        if let Some(held) = picks::loaded(w, Class::Int, self.width, start) {
            return Some(reg(moved(w, Dest::Fresh, held)));
        }
        if memory::is_blocked(w, self.width, start) {
            return None;
        }
        Some(memory::load_at(w, Dest::Fresh, Class::Float, self.width, start))
    }

    /// A vector register with the bytes. The check finds out if the first two misled.
    fn word(self, w: &mut Walk) -> Option<Operand>
        requires { WalkOk w.old × SideOk w.old self }
        ensures { Proposes w.old w.new self.of.mask result }
    {
        if let Some(bits) = self.numbers(w) {
            return Some(reg(moved(w, Dest::Fresh, imm(bits))));
        }
        let first = self.byte(w, 0)?;
        let second = self.byte(w, 1)?;
        if !same(first.word, second.word) {
            let start = loaded_from(w, first)?;
            return self.loaded(w, start);
        }
        if first.nth != 0 {
            return None;
        }
        let whole = reg(moved(w, Dest::Fresh, first.word));
        if second.nth != 0 {
            return Some(whole);
        }
        let op = if self.first % 16 == 0 {
            VectorOp::SpreadLow
        } else {
            VectorOp::SpreadHigh
        };
        Some(fresh(w, LaneOp::Vector { op }, Width::W8, whole, whole))
    }

    /// The same, by an operation on lanes if one gave the first byte.
    fn lanes(self, w: &mut Walk) -> Option<Operand>
        requires { WalkOk w.old × SideOk w.old self }
        ensures { Proposes w.old w.new self.of.mask result }
    {
        let first = self.tested(w, 0)?;
        let Some(step) = step_of(w, first) else {
            return self.word(w);
        };
        let op = LaneOp::Each { op: step.op };
        if !lanes::has(&w.t.lanes, op, Width::W8) {
            return None;
        }
        let stepped = true;
        let before = Side { stepped, ..self }.word(w)?;
        let by = moved(w, Dest::Fresh, imm(word::mul(step.by, EACH_BYTE)));
        Some(fresh(w, op, Width::W8, before, reg(by)))
    }
}

/// The width of the word for the bits from `first` on.
fn width_at(first: u32, count: u32) -> Width {
    if count.saturating_sub(first) >= 8 {
        Width::W64
    } else {
        Width::W32
    }
}

/// Two words, which lines take side by side.
#[derive(Clone, Copy)]
struct Words {
    low: Operand,
    high: Operand,
}

/// One side of the tests for sixteen bits from `first` on. Where eight or fewer are left, both
/// words are one.
fn words(w: &mut Walk, of: Tests, first: u32, count: u32, right: bool) -> Option<Words>
    requires { WalkOk w.old × Live (out_of w.old) of.mask × (first ≤ 48) }
    ensures { ProposesBoth w.old w.new of.mask result }
{
    let below = Side {
        of,
        first,
        width: width_at(first, count),
        right,
        stepped: false,
    };
    let low = below.lanes(w)?;
    if count <= first + 8 {
        return Some(Words { low, high: low });
    }
    let above = Side {
        first: first + 8,
        width: width_at(first + 8, count),
        ..below
    };
    let high = above.lanes(w)?;
    Some(Words { low, high })
}

fn tops(w: &mut Walk, masks: Words) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) masks.low × Live (out_of w.old) masks.high }
    ensures { Emits w.old w.new (masks.low ∷ masks.high ∷ []) (result ∷ []) }
{
    let dst = w.target(Dest::Fresh);
    let line = Inst::Lanes {
        op: TOPS,
        w: Width::W8,
        dst,
        lhs: masks.low,
        rhs: masks.high,
    };
    w.define(line, dst, known::of_width(Width::W16))
}

/// The outcomes of the tests for sixteen bits from `first` on. `like` is the first test.
fn sixteen(w: &mut Walk, of: Tests, first: u32, count: u32, like: Flag) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) of.mask × (first ≤ 48) }
    ensures { Proposes w.old w.new of.mask result }
{
    let left = words(w, of, first, count, false)?;
    let cond = like.cond;
    if cond == Cond::Uge && same(like.rhs.word, imm(TOP)) {
        return Some(tops(w, left));
    }
    let right = words(w, of, first, count, true)?;
    let op = LaneOp::Test { cond };
    let low = fresh(w, op, Width::W8, left.low, right.low);
    if count <= first + 8 {
        return Some(tops(w, Words { low, high: low }));
    }
    let high = fresh(w, op, Width::W8, left.high, right.high);
    Some(tops(w, Words { low, high }))
}

fn outcomes(w: &mut Walk, of: Tests, count: u32, like: Flag) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) of.mask }
    ensures { Proposes w.old w.new of.mask result }
{
    let mut all = sixteen(w, of, 0, count, like)?;
    let mut first = 16;
    while first < count.min(64) {
        let more = sixteen(w, of, first, count, like)?;
        let by = imm(first as u64);
        let raised = arith::plain(w, Dest::Fresh, BinOp::Shl, size_for(count), more, by);
        all = arith::plain(w, Dest::Fresh, BinOp::Or, size_for(count), raised, all);
        first += 16;
    }
    Some(all)
}

fn size_for(count: u32) -> Size {
    if count > 32 { Size::S64 } else { Size::S32 }
}

/// The number whose low `count` bits are set.
fn ones(count: u32) -> u64 {
    if count >= 64 {
        u64::MAX
    } else {
        !(u64::MAX << count)
    }
}

fn has_lines(w: &Walk, cond: Cond) -> bool {
    let spread = LaneOp::Vector {
        op: VectorOp::SpreadLow,
    };
    lanes::has(&w.t.lanes, TOPS, Width::W8)
        && lanes::has(&w.t.lanes, LaneOp::Test { cond }, Width::W8)
        && lanes::has(&w.t.lanes, spread, Width::W8)
}

/// The outcomes without those of lanes past `count`.
fn cut_to(w: &mut Walk, found: Operand, count: u32) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) found }
    ensures { Emits w.old w.new (found ∷ []) (result ∷ []) }
{
    if count % 16 == 0 {
        return found;
    }
    let low = imm(ones(count));
    arith::plain(w, Dest::Fresh, BinOp::And, size_for(count), found, low)
}

fn flip_if(w: &mut Walk, found: Operand, count: u32, flipped: bool) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) found }
    ensures { Emits w.old w.new (found ∷ []) (result ∷ []) }
{
    if !flipped {
        return found;
    }
    let low = imm(ones(count));
    arith::plain(w, Dest::Fresh, BinOp::Xor, size_for(count), found, low)
}

/// The flags of one test in each bit.
fn flags(w: &mut Walk, of: Tests, count: u32) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) of.mask }
    ensures { Proposes w.old w.new of.mask result }
{
    let like = of.link(w, 0)?.flag;
    if !has_lines(w, like.cond) {
        return None;
    }
    let found = outcomes(w, of, count, like)?;
    let kept = cut_to(w, found, count);
    Some(flip_if(w, kept, count, like.flipped))
}

/// How many tests come before the last in the lowest bit.
fn before_last(w: &Walk, mask: Operand, flipped: bool) -> Option<u32>
    requires { WalkOk w.now × Live (out_of w.now) mask }
{
    for after in 0..MAX_TESTS {
        let of = Tests {
            mask,
            flipped,
            after,
        };
        if of.link(w, 0)?.rest.is_none() {
            return Some(after);
        }
    }
    None
}

/// Whether the bits join tests only when they are read the other way.
pub fn is_flipped(w: &Walk, mask: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) mask }
{
    before_last(w, mask, false).is_none()
}

/// A word that may be `mask`, whose low `count` bits are flags.
pub fn mask(w: &mut Walk, mask: Operand, count: u32, flipped: bool) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) mask }
    ensures { Proposes w.old w.new mask result }
{
    let mut after = before_last(w, mask, flipped)?;
    let last = Tests {
        mask,
        flipped,
        after,
    };
    let mut all = flags(w, last, count)?;
    while after > 0 {
        after -= 1;
        let more = flags(w, Tests { after, ..last }, count)?;
        all = arith::plain(w, Dest::Fresh, BinOp::Or, size_for(count), all, more);
    }
    Some(flip_if(w, all, count, flipped))
}
