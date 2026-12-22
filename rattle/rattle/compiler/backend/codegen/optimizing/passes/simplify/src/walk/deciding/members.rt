// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Or` of flags that each test one word against a span of numbers, as one bit of a mask.

ghost {
  from Rattle.simplify.specs.Rules.Members use
    Both as Both_, Fits, Masks, Near, PartOf, Spells, in_set, place_in
};
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Holding, Live, Readable as Readable_, Valued, WalkOk, out_of, values_of, word_of
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith;
use crate::walk::deciding::flags::{Span, said_by};
use crate::walk::deciding::narrow;
use crate::walk::state::{Dest, Stage, Walk, held};
use crate::walk::tables::values::{Values, def};
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Func, INSTS, Inst, Operand};
use mid_func::operand::{imm, reg, same};
use shallow::Descent;
use support::word;

/// The low `w` bits of `of`, counted from `base`.
#[derive(Clone, Copy)]
pub struct Scale {
    pub of: Operand,
    pub w: Width,
    pub base: u64,
}

/// The numbers whose bits are set.
#[derive(Clone, Copy)]
pub struct Set {
    pub on: Scale,
    pub mask: u64,
}

/// The numbers that lie in the span once the bits of `raised` are set, as `flags` tests twins.
#[derive(Clone, Copy)]
pub struct Part {
    pub span: Span,
    pub raised: u64,
}

/// What the spans under an `Or` cover, and how many they are.
#[derive(Clone, Copy)]
struct Cover {
    all: Span,
    spans: u32,
}

/// A chain of this many `Or`s is read, which bounds the work for each.
const MAX_DEPTH: u32 = 8;

const ROOM: usize = MAX_DEPTH as usize + 1;

/// The flags under an `Or`.
type Flags = Descent<Operand, ROOM>;

/// Two spans take no more instructions as two tests.
const MIN_SPANS: u32 = 3;

/// The bit for every number outside the mask's reach, which is never set.
const OUTSIDE: u64 = 63;

/// A number below a base up to this one wraps to far above the mask.
const MAX_BASE: u64 = 1 << 31;

fn part_of(out: &Func, v: &Values, flag: Operand) -> Option<Part>
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { PartOf out.now v.now flag result }
{
    let span = said_by(out, v, flag)?;
    let plain = Part { span, raised: 0 };
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = def(out, v, span.of)
    else {
        return Some(plain);
    };
    let BinOp::Or = op else {
        return Some(plain);
    };
    let Operand::Imm { bits } = rhs else {
        return Some(plain);
    };
    if s != word::size_for(span.w) || bits > span.hi {
        return Some(plain);
    }
    let Span { w, lo, hi, .. } = span;
    let span = Span { of: lhs, w, lo, hi };
    Some(Part { span, raised: bits })
}

impl Cover {
    fn of(part: Part) -> Cover {
        let Span { of, w, lo, hi } = part.span;
        let lo = lo.saturating_sub(part.raised);
        let all = Span { of, w, lo, hi };
        let spans = if part.raised == 0 { 1 } else { 2 };
        Cover { all, spans }
    }

    fn with(self, other: Cover) -> Cover {
        let all = Span {
            of: self.all.of,
            w: self.all.w,
            lo: u64::min(self.all.lo, other.all.lo),
            hi: u64::max(self.all.hi, other.all.hi),
        };
        let spans = self.spans.saturating_add(other.spans);
        Cover { all, spans }
    }
}

fn cover_of(out: &Func, v: &Values, flag: Operand) -> Option<Cover>
    requires { Readable_ out.now v.now × Live out.now flag }
{
    let mut cover: Option<Cover> = None;
    let mut flags = Flags::new(flag, MAX_DEPTH);
    while let Some((next, depth)) = flags.next() {
        if let Some(part) = part_of(out, v, next) {
            cover = match cover {
                Some(earlier) => Some(earlier.with(Cover::of(part))),
                None => Some(Cover::of(part)),
            };
            continue;
        }
        match def(out, v, next) {
            Inst::Bin {
                op: BinOp::Or,
                lhs,
                rhs,
                ..
            } if depth > 0 => flags.enter_both(lhs, rhs),
            _ => return None,
        }
    }
    cover
}

impl Scale {
    /// Whether each number of the part has a bit below `OUTSIDE`.
    fn fits(self, part: Part) -> bool
        ensures { T result → Fits self part }
    {
        let span = part.span;
        if !same(span.of, self.of) || span.w != self.w {
            return false;
        }
        self.base <= span.lo.saturating_sub(part.raised)
            && self.base <= MAX_BASE
            && span.hi.saturating_sub(self.base) < OUTSIDE
    }

    fn bits_of(self, part: Part) -> u64
        requires { Fits self part }
        ensures { Spells result part self.base }
    {
        let mut mask = 0;
        for k in 0..OUTSIDE {
            let n = (self.base + k) | part.raised;
            if part.span.lo <= n && n <= part.span.hi {
                mask |= 1u64 << k;
            }
        }
        mask
    }
}

/// The mask that the flag reads as one bit, if every span under it fits.
fn mask_of(out: &Func, v: &Values, on: Scale, flag: Operand) -> Option<u64>
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { Masks out.now v.now on flag result }
{
    let mut mask = 0;
    let mut flags = Flags::new(flag, MAX_DEPTH);
    while let Some((next, depth)) = flags.next() {
        if let Some(part) = part_of(out, v, next) {
            if !on.fits(part) {
                return None;
            }
            mask |= on.bits_of(part);
            continue;
        }
        match def(out, v, next) {
            Inst::Bin {
                op: BinOp::Or,
                lhs,
                rhs,
                ..
            } if depth > 0 => flags.enter_both(lhs, rhs),
            _ => return None,
        }
    }
    Some(mask)
}

/// Whether an `Or` of the block reads what the rule is to write, and so may test a larger set. If
/// that one then finds none, as past `MAX_DEPTH` or beside another word's flag, the flags stay.
fn is_joined_again(w: &Walk, dest: Dest) -> bool {
    let Dest::Reg { reg: dst } = dest else {
        return false;
    };
    let insts = w.f.blocks[w.block.id as usize % BLOCKS].insts;
    for k in 0..insts.len {
        let inst = w.f.insts[(insts.first as usize + k as usize) % INSTS];
        if let Inst::Bin { op, lhs, rhs, .. } = inst {
            if op == BinOp::Or && (same(lhs, reg(dst)) || same(rhs, reg(dst))) {
                return true;
            }
        }
    }
    false
}

/// The set that `a | b` tests. `vector` reads the flags, so only the last walk asks.
pub fn of_both(w: &Walk, dest: Dest, s: Size, a: Operand, b: Operand) -> Option<Set>
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b }
    ensures { Both_ (out_of w.now) (values_of w.now) s a b result }
{
    if w.stage == Stage::Early {
        return None;
    }
    let v = &w.t.values;
    let cover = cover_of(w.out, v, a)?.with(cover_of(w.out, v, b)?);
    let all = cover.all;
    let base = if all.hi < OUTSIDE { 0 } else { all.lo };
    if cover.spans < MIN_SPANS || all.w == Width::W64 || base > MAX_BASE {
        return None;
    }
    let on = Scale {
        of: all.of,
        w: all.w,
        base,
    };
    let left = mask_of(w.out, v, on, a)?;
    let right = mask_of(w.out, v, on, b)?;
    if is_joined_again(w, dest) {
        return None;
    }
    let mask = left | right;
    Some(Set { on, mask })
}

/// The number's place in the mask.
fn place(w: &mut Walk, on: Scale) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) on.of × Near on }
    ensures { Valued w.old w.new Dest.Fresh (Holding on.of) (word_of (place_in on)) result }
{
    let whole = arith::zext(w, Dest::Fresh, on.w, on.of);
    let back = word::low(Width::W32, word::neg(on.base));
    let from = arith::added(w, Dest::Fresh, Size::S32, whole, back);
    narrow::at_most(w, from, OUTSIDE)
}

pub fn flag(w: &mut Walk, dest: Dest, set: Set) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) set.on.of × Near set.on
    }
    ensures {
        Valued w.old w.new dest (Holding set.on.of) (word_of (in_set set.on set.mask)) result
    }
{
    let at = place(w, set.on);
    let mask = held(w, imm(set.mask));
    let down = arith::plain(w, Dest::Fresh, BinOp::Shr, Size::S64, mask, at);
    arith::plain(w, dest, BinOp::And, Size::S32, down, imm(1))
}
