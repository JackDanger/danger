// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Follows a bit of a word back to the test that set it.

ghost { from Rattle.machine.specs.Sizes use size };
ghost {
  from Rattle.simplify.specs.Rules.Flagging use
    BitIs, Earlier, IsAll, IsClear, MovedBit, OfBit, OfLane, OfTest, Orders, SharedBy, Shares,
    SideBit, Stands
};
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from Rattle.walk_rules.specs.Lemmas.Tests use Plain };
ghost { from RattleLanguage.Bits use bit_at as bit };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bits };

use crate::walk::bytes::{Byte, are_apart};
use crate::walk::tables::values::{Values, def};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, LaneOp, Operand, Test, VectorOp};
use mid_func::operand::{imm, reg, same};
use support::word;

/// Bit `nth` of `word`, or with `flipped` its opposite.
#[derive(Clone, Copy)]
pub struct Bit {
    pub word: Operand,
    pub nth: u32,
    pub flipped: bool,
}

/// Whether a test of two bytes holds, or with `flipped` fails. The condition is one that lanes have.
#[derive(Clone, Copy)]
pub struct Flag {
    pub cond: Cond,
    pub lhs: Byte,
    pub rhs: Byte,
    pub flipped: bool,
}

impl Flag {
    fn of(cond: Cond, lhs: Byte, rhs: Byte, flipped: bool) -> Flag
        ensures { result ≡ record { cond = cond; lhs = lhs; rhs = rhs; flipped = flipped } }
    {
        Flag {
            cond,
            lhs,
            rhs,
            flipped,
        }
    }
}

fn has_bit(bits: u64, nth: u32) -> bool
    requires { nth < 64 }
    ensures { result ≡ bit bits nth }
{
    (bits >> nth) & 1 == 1
}

pub fn is_clear(v: &Values, word: Operand, nth: u32) -> bool
    requires { InTable word × (nth < 64) }
    ensures { T result → IsClear v.now word nth }
{
    has_bit(v.known_of(word).zeros, nth)
}

pub fn bits_of(s: Size) -> u32
    ensures { result ≡ bits (size s) }
{
    word::bits(word::width_of(s))
}

/// Whether the word is a number with the bit, or an or with one.
pub fn is_set(out: &Func, v: &Values, word: Operand, nth: u32) -> bool
    requires { Readable_ out.now v.now × Live out.now word × (nth < 64) }
    ensures { T result → BitIs out.now v.now word nth true }
{
    if let Operand::Imm { bits } = word {
        return has_bit(bits, nth);
    }
    match def(out, v, word) {
        Inst::Bin {
            op: BinOp::Or,
            s,
            rhs: Operand::Imm { bits },
            ..
        } if nth < bits_of(s) => has_bit(bits, nth),
        _ => false,
    }
}

/// Whether `with` is an or of `without` and a word that lacks the bit.
fn shares(out: &Func, v: &Values, with: Operand, without: Operand, nth: u32) -> bool
    requires { Readable_ out.now v.now × Live out.now with × (nth < 64) }
    ensures { T result → Shares out.now v.now with without nth }
{
    match def(out, v, with) {
        Inst::Bin {
            op: BinOp::Or,
            s,
            lhs,
            rhs,
            ..
        } if nth < bits_of(s) && same(lhs, without) => is_clear(v, rhs, nth),
        _ => false,
    }
}

/// The most tests that one bit joins.
pub const MAX_TESTS: u32 = 4;

/// The word whose bit both sides of a select have. `other` may be selects of `with` and that word.
fn shared(out: &Func, v: &Values, with: Operand, other: Operand, nth: u32) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now with × Live out.now other × (nth < 64) }
    ensures { SharedBy out.now v.now with other nth result }
{
    let mut at = other;
    for counter in 0..MAX_TESTS {
        if shares(out, v, with, at, nth) {
            return Some(at);
        }
        match def(out, v, at) {
            Inst::Select { yes, no, .. } if same(yes, with) => at = no,
            Inst::Select { yes, no, .. } if same(no, with) => at = yes,
            _ => return None,
        }
    }
    None
}

impl Bit {
    pub fn of(self, word: Operand) -> Bit
        ensures { result ≡ record { word = word; nth = self.nth; flipped = self.flipped } }
    {
        Bit { word, ..self }
    }

    /// Whether the word has no other bit.
    fn is_all(self, v: &Values) -> bool
        requires { InTable self.word }
        ensures { T result → IsAll v.now self }
    {
        if self.nth != 0 {
            return false;
        }
        v.known_of(self.word).hi <= 1
    }

    /// The side of an or that has the bit, where the other has 0.
    fn side(self, out: &Func, v: &Values, a: Operand, b: Operand) -> Option<Bit>
        requires { Readable_ out.now v.now × Live out.now a × Live out.now b × (self.nth < 64) }
        ensures { SideBit out.now v.now self a b result }
    {
        if is_clear(v, b, self.nth) {
            Some(self.of(a))
        } else if is_clear(v, a, self.nth) {
            Some(self.of(b))
        } else {
            None
        }
    }

    /// The bit of its first operand that an operation with a number leaves here.
    fn moved(self, op: BinOp, s: Size, word: Operand, by: Operand) -> Option<Bit>
        requires { self.nth < bits (size s) }
        ensures { MovedBit self op s word by result }
    {
        let Operand::Imm { bits } = by else {
            return None;
        };
        match op {
            BinOp::And if has_bit(bits, self.nth) => Some(self.of(word)),
            BinOp::Xor => Some(Bit {
                word,
                nth: self.nth,
                flipped: self.flipped != has_bit(bits, self.nth),
            }),
            BinOp::Shl if bits <= self.nth as u64 => Some(Bit {
                word,
                nth: self.nth - bits as u32,
                flipped: self.flipped,
            }),
            _ => None,
        }
    }

    /// The bit that the writer of this one copied.
    fn before(self, out: &Func, v: &Values) -> Option<Bit>
        requires { Readable_ out.now v.now × Stands out.now self }
        ensures { Earlier out.now v.now self result }
    {
        match def(out, v, self.word) {
            Inst::Zext { from, src, .. } if self.nth < word::bits(from) => Some(self.of(reg(src))),
            Inst::Bin {
                op,
                s,
                lhs,
                rhs,
                ..
            } if self.nth < bits_of(s) => {
                if op == BinOp::Or || (op == BinOp::Add && are_apart(out, v, s, lhs, rhs)) {
                    self.side(out, v, lhs, rhs)
                } else {
                    self.moved(op, s, lhs, rhs)
                }
            }
            Inst::Select { yes, no, .. } => {
                if let Some(both) = shared(out, v, yes, no, self.nth) {
                    return Some(self.of(both));
                }
                let both = shared(out, v, no, yes, self.nth)?;
                Some(self.of(both))
            }
            _ => None,
        }
    }

    /// The test of a word that is 0 or 1.
    fn not_zero(self, out: &Func, v: &Values) -> Option<Flag>
        requires { Readable_ out.now v.now × Stands out.now self }
        ensures { OfBit out.now v.now self result }
    {
        if !self.is_all(v) {
            return None;
        }
        let test = Test::Int {
            cond: Cond::Ne,
            w: Width::W8,
            lhs: self.word,
            rhs: imm(0),
        };
        of_test(out, v, test, self.flipped)
    }

    /// The flag that the writer of the bit put there.
    pub fn flag(self, out: &Func, v: &Values) -> Option<Flag>
        requires { Readable_ out.now v.now × Stands out.now self }
        ensures { OfBit out.now v.now self result }
    {
        match def(out, v, self.word) {
            Inst::Set { test, .. } if self.nth == 0 => of_test(out, v, test, self.flipped),
            Inst::Select { test, yes, no, .. } => {
                if is_set(out, v, yes, self.nth) && is_clear(v, no, self.nth) {
                    of_test(out, v, test, self.flipped)
                } else if is_set(out, v, no, self.nth) && is_clear(v, yes, self.nth) {
                    of_test(out, v, test, !self.flipped)
                } else {
                    None
                }
            }
            Inst::Lanes {
                op: LaneOp::Vector { op: VectorOp::Tops },
                w: Width::W8,
                lhs,
                rhs,
                ..
            } if self.nth < 16 => {
                if self.nth < 8 {
                    Some(of_lane(out, v, lhs, self.nth, self.flipped))
                } else {
                    Some(of_lane(out, v, rhs, self.nth - 8, self.flipped))
                }
            }
            _ => self.not_zero(out, v),
        }
    }
}

/// The test as one that lanes have.
fn ordered(cond: Cond, a: Byte, b: Byte, flipped: bool) -> Flag
    ensures { Orders cond a b flipped result }
{
    match cond {
        Cond::Eq | Cond::Uge | Cond::Sgt => Flag::of(cond, a, b, flipped),
        Cond::Ne => Flag::of(Cond::Eq, a, b, !flipped),
        Cond::Ult => Flag::of(Cond::Uge, a, b, !flipped),
        Cond::Ule => Flag::of(Cond::Uge, b, a, flipped),
        Cond::Ugt => Flag::of(Cond::Uge, b, a, !flipped),
        Cond::Sle => Flag::of(Cond::Sgt, a, b, !flipped),
        Cond::Slt => Flag::of(Cond::Sgt, b, a, flipped),
        Cond::Sge => Flag::of(Cond::Sgt, b, a, !flipped),
    }
}

fn is_unsigned(cond: Cond) -> bool
    ensures { T result → Plain cond }
{
    match cond {
        Cond::Eq | Cond::Ne | Cond::Ult | Cond::Ule | Cond::Ugt | Cond::Uge => true,
        Cond::Slt | Cond::Sle | Cond::Sgt | Cond::Sge => false,
    }
}

/// A test of bytes, or a wider one without signs of numbers that fit a byte.
pub fn of_test(out: &Func, v: &Values, test: Test, flipped: bool) -> Option<Flag>
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { OfTest out.now v.now test flipped result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return None;
    };
    let a = Byte { word: lhs, nth: 0 };
    let b = Byte { word: rhs, nth: 0 };
    if w == Width::W8 {
        return Some(ordered(cond, a, b, flipped));
    }
    if !is_unsigned(cond) || !v.known_of(lhs).fits(Width::W8) {
        return None;
    }
    if !v.known_of(rhs).fits(Width::W8) {
        return None;
    }
    Some(ordered(cond, a, b, flipped))
}

/// The least byte whose top bit is set.
pub const TOP: u64 = 0x80;

/// What the top bit of lane `nth` tells: the test that made the lane, or else its own sign.
fn of_lane(out: &Func, v: &Values, mask: Operand, nth: u32, flipped: bool) -> Flag
    requires { Readable_ out.now v.now × Live out.now mask × (nth < 8) }
    ensures { OfLane out.now v.now mask nth flipped result }
{
    let Inst::Lanes {
        op: LaneOp::Test { cond },
        w: Width::W8,
        lhs,
        rhs,
        ..
    } = def(out, v, mask)
    else {
        let own = Byte { word: mask, nth };
        let top = Byte {
            word: imm(TOP),
            nth: 0,
        };
        return Flag::of(Cond::Uge, own, top, flipped);
    };
    let a = Byte { word: lhs, nth };
    let b = Byte { word: rhs, nth };
    ordered(cond, a, b, flipped)
}

/// A bit of the longest mask lies under two lines for each other bit, and a few of its own.
const MAX_DEPTH: u32 = 140;

/// The bit as far back as lines copied it, or as it was the whole word.
pub fn settled(out: &Func, v: &Values, bit: Bit) -> Option<Bit>
    requires { Readable_ out.now v.now × Stands out.now bit }
    ensures { Earlier out.now v.now bit result }
{
    let mut at = bit;
    for counter in 0..MAX_DEPTH {
        let Some(earlier) = at.before(out, v) else {
            return Some(at);
        };
        if at.is_all(v) && !earlier.is_all(v) {
            return Some(at);
        }
        at = earlier;
    }
    None
}
