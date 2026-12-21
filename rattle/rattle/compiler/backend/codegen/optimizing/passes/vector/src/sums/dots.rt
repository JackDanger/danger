// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Products of lanes with their signs: whole products, and products of 16 bits added two by two for
//! a sum modulo 2^32.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.vector.specs.Turns.Bounds use Filled, Shapely };
ghost { from Rattle.vector.specs.Turns.Moment use Set, scene_of };
ghost {
  from Rattle.vector.specs.Sums use
    Moved, SignedAdded as Added, SignedPairs, SumsOk, TookPart, nsums_of, sum_at
};
ghost { from Rattle.vector.specs.View use Found };
ghost { from Rattle.vector.specs.Widths use LongIn, SignedPair };
ghost { from Rattle.vector.types use roles-Fold as Fold };

use crate::body::Body;
use crate::bounds::Bounds;
use crate::bounds::distance::Two;
use crate::groups::{is_wider, vector};
use crate::sums;
use crate::sums::totals::Words;
use crate::sums::{Held, totals};
use crate::turn::Turn;
use crate::widths::signed::signed_fit;
use machine::{Size, Width};
use mid::{BinOp, Func, Inst, LaneSet, Operand, VectorOp};
use mid_func::lanes;

/// The narrower lanes whose whole products give a product in `w` bits.
pub fn long_product(
    f: &Func,
    t: &Turn,
    b: &Bounds,
    set: &LaneSet,
    w: Width,
    lhs: Operand,
    rhs: Operand,
) -> Option<Width>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { LongIn f.now t.now b.now w lhs rhs result }
{
    let mut half = signed_fit(f, t, b, w, lhs, rhs);
    if w == Width::W64 && half != w && !lanes::has(set, vector(VectorOp::MulLongLow), half) {
        half = Width::W32;
    }
    if is_wider(w, half) && lanes::has(set, vector(VectorOp::MulLongLow), half) {
        Some(half)
    } else {
        None
    }
}

/// The factors of a product of signed numbers of 16 bits, where one line multiplies and adds them.
/// `None` where both factors fit in 15 bits, which `paired_products` takes for a sum of any width.
pub fn pair(f: &Func, t: &Turn, b: &Bounds, set: &LaneSet, part: Operand) -> Option<Two>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { SignedPair f.now t.now b.now part result }
{
    let Operand::Reg { reg: r } = part else {
        return None;
    };
    let Some(row) = t.writer(f, r) else {
        return None;
    };
    let Inst::Bin {
        op: BinOp::Mul,
        lhs,
        rhs,
        ..
    } = t.row(f, row)
    else {
        return None;
    };
    let half = signed_fit(f, t, b, Width::W32, lhs, rhs);
    if is_wider(half, Width::W16) {
        return None;
    }
    if !lanes::has(set, vector(VectorOp::MulAdd), Width::W16) {
        return None;
    }
    if b.of(f, t, lhs) | b.of(f, t, rhs) <= 0x7fff {
        return None;
    }
    Some(Two { x: lhs, y: rhs })
}

/// The lanes of 32 bits of the part, if it is such a product.
pub fn products(b: &mut Body, part: Operand) -> Option<Words>
    requires { Set b.old }
    ensures { SignedPairs b.old b.new part result }
{
    let Some(two) = pair(b.f, b.t, &b.p.bounds, b.e.set, part) else {
        return None;
    };
    let x = b.value(two.x, Width::W16);
    let y = b.value(two.y, Width::W16);
    b.e.must_fill(Width::W16);
    let sums = b.e.wordwise(vector(VectorOp::MulAdd), x, y);
    let len = b.e.words(Width::W16);
    let of = sums.at(Width::W32);
    Some(Words { of, len })
}

/// Takes the part into the sum, if the sum is of words of 32 bits and the part is such a product.
pub fn add(b: &mut Body, held: &Held, nth: usize, op: BinOp, part: Operand, w: Width) -> bool
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × ((s : Size) × ((sum_at (scene_of b.old) nth).fold ≡ Fold.By op s))
    }
    ensures { Added b.old b.new held.now nth op part result }
{
    let to = b.sums[nth];
    if op != BinOp::Add {
        return false;
    }
    if to.w != Width::W32 || w != Width::W32 {
        return false;
    }
    if held.wholes[nth] != Size::S32 {
        return false;
    }
    let Some(words) = products(b, part) else {
        return false;
    };
    b.sums[nth] = totals::taken(&mut b.e, to, op, words);
    true
}

pub fn add_part(b: &mut Body, held: &Held, nth: usize, op: BinOp, part: Operand, w: Width)
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × ((s : Size) × ((sum_at (scene_of b.old) nth).fold ≡ Fold.By op s))
    }
    ensures { Moved b.old b.new held.now nth × TookPart b.old b.new held.now nth op part }
{
    if !add(b, held, nth, op, part, w) {
        sums::add_plain(b, held, nth, op, part, w);
    }
}
