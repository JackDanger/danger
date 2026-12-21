// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bit that is set where any of a few tests holds, and the check that two words have the same.

ghost {
  from Rattle.simplify.specs.Rules.Flagging use
    Agree, AgreeAt, BitIs, EitherOf, LeafOf, LinkOf, OfBit, SameFlag, Stands
};
ghost { from Rattle.simplify.specs.Rules.Gathering use Standing };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::bytes::masks::places::same_byte;
use crate::walk::bytes::masks::traced::{
    Bit, Flag, MAX_TESTS, bits_of, is_clear, is_set, of_test, settled,
};
use crate::walk::state::Walk;
use crate::walk::tables::values::{Values, def};
use mid::{BinOp, Func, Inst, Operand};

/// The bit is set where the flag holds or `rest` is set.
#[derive(Clone, Copy)]
pub struct Link {
    pub flag: Flag,
    pub rest: Option<Bit>,
}

fn flag_of(out: &Func, v: &Values, bit: Bit) -> Option<Flag>
    requires { Readable_ out.now v.now × Stands out.now bit }
    ensures { OfBit out.now v.now bit result }
{
    settled(out, v, bit)?.flag(out, v)
}

/// Whether the word makes the bit read as set.
fn sets(out: &Func, v: &Values, bit: Bit, word: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now word × (bit.nth < 64) }
    ensures { T result → BitIs out.now v.now word bit.nth (not bit.flipped) }
{
    if bit.flipped {
        is_clear(v, word, bit.nth)
    } else {
        is_set(out, v, word, bit.nth)
    }
}

/// The link for a bit that is set where either of two is.
fn either(out: &Func, v: &Values, a: Bit, b: Bit) -> Option<Link>
    requires { Readable_ out.now v.now × Stands out.now a × Stands out.now b }
    ensures { EitherOf out.now v.now a b result }
{
    if let Some(flag) = flag_of(out, v, b) {
        let rest = Some(a);
        return Some(Link { flag, rest });
    }
    let flag = flag_of(out, v, a)?;
    let rest = Some(b);
    Some(Link { flag, rest })
}

/// The link that the writer of the bit makes of a test and a word, or of two words.
fn joined(out: &Func, v: &Values, bit: Bit) -> Option<Link>
    requires { Readable_ out.now v.now × Stands out.now bit }
    ensures { LinkOf out.now v.now bit result }
{
    match def(out, v, bit.word) {
        Inst::Select { test, yes, no, .. } => {
            if sets(out, v, bit, yes) {
                let flag = of_test(out, v, test, false)?;
                let rest = Some(bit.of(no));
                Some(Link { flag, rest })
            } else if sets(out, v, bit, no) {
                let flag = of_test(out, v, test, true)?;
                let rest = Some(bit.of(yes));
                Some(Link { flag, rest })
            } else {
                None
            }
        }
        Inst::Bin {
            op: BinOp::Or,
            s,
            lhs,
            rhs,
            ..
        } if !bit.flipped && bit.nth < bits_of(s) => either(out, v, bit.of(lhs), bit.of(rhs)),
        Inst::Bin {
            op: BinOp::And,
            s,
            lhs,
            rhs,
            ..
        } if bit.flipped && bit.nth < bits_of(s) => either(out, v, bit.of(lhs), bit.of(rhs)),
        _ => None,
    }
}

pub fn link(out: &Func, v: &Values, bit: Bit) -> Option<Link>
    requires { Readable_ out.now v.now × Stands out.now bit }
    ensures { LinkOf out.now v.now bit result }
{
    let at = settled(out, v, bit)?;
    match at.flag(out, v) {
        Some(flag) => Some(Link { flag, rest: None }),
        None => joined(out, v, at),
    }
}

/// The link after so many others.
pub fn leaf(out: &Func, v: &Values, bit: Bit, after: u32) -> Option<Link>
    requires { Readable_ out.now v.now × Stands out.now bit }
    ensures { LeafOf out.now v.now bit result }
{
    let mut at = bit;
    for counter in 0..after {
        at = link(out, v, at)?.rest?;
    }
    link(out, v, at)
}

fn same_flag(w: &Walk, x: Flag, y: Flag) -> bool
    requires {
        WalkOk w.now
        × Standing (out_of w.now) x.lhs
        × Standing (out_of w.now) x.rhs
        × Standing (out_of w.now) y.lhs
        × Standing (out_of w.now) y.rhs
    }
    ensures { T result → SameFlag w.now x y }
{
    if x.cond != y.cond || x.flipped != y.flipped || !same_byte(w, x.lhs, y.lhs) {
        return false;
    }
    same_byte(w, x.rhs, y.rhs)
}

fn agree_at(w: &Walk, a: Operand, b: Operand, nth: u32, flipped: bool) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b × (nth < 64) }
    ensures { T result → AgreeAt w.now a b nth }
{
    let mut x = Bit {
        word: a,
        nth,
        flipped,
    };
    let mut y = x.of(b);
    for counter in 0..MAX_TESTS {
        let Some(left) = link(w.out, &w.t.values, x) else {
            return false;
        };
        let Some(right) = link(w.out, &w.t.values, y) else {
            return false;
        };
        if !same_flag(w, left.flag, right.flag) {
            return false;
        }
        let Some(more) = left.rest else {
            return matches!(right.rest, None);
        };
        let Some(other) = right.rest else {
            return false;
        };
        x = more;
        y = other;
    }
    false
}

fn fits(most: u64, count: u32) -> bool
    requires { count ≤ 64 }
    ensures { T result → most < 2 ^ count }
{
    if count == 64 {
        return true;
    }
    most < 1u64 << count
}

/// Whether the two words fit `count` bits, which join the same tests, as they are or `flipped`.
pub fn agree(w: &Walk, a: Operand, b: Operand, count: u32, flipped: bool) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b × (count ≤ 64) }
    ensures { T result → Agree w.now a b }
{
    if !fits(w.t.values.known_of(a).hi, count) {
        return false;
    }
    if !fits(w.t.values.known_of(b).hi, count) {
        return false;
    }
    for nth in 0..count {
        if !agree_at(w, a, b, nth, flipped) {
            return false;
        }
    }
    true
}
