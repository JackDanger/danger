//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The sine and cosine of a vector of `f32`s. Their reduction needs so many digits that `f64`s are quicker than pairs.

use super::floats::{Floats, bits};
use super::four::{Reals, Words, reals};
use super::pairs::Guess;
use super::wide::{SIGN, narrowed, spread, widened};
use crate::num::elementary::exact::Real;
use crate::simd::{LaneCount, SupportedLaneCount};

ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use Each, real, word };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Pairs use AreRight, Where };

/// The half turns in a radian are the sum of two parts.
const RATE: Real = 0.3183098861837907;
const RATE_LOW: Real = -1.9678676675182486e-17;

/// Adding this, 1.5 * 2^52 + 1, rounds to a whole number, whose last bit is then flipped.
const ODD: Real = 6755399441055745.0;

#[inline(always)]
pub(super) fn sin<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    requires { specs.wide_model.IsFew N }
    ensures {
        AreRight N (Where specs.pairs_model.usual_wave (specs.one_lane.sin specs.lanes.binary32)) x.lanes
            result.values.lanes result.sure.lanes
    }
{
    let x = x.to_bits();
    let (first, second) = spread(x & bits(0x7fff_ffff));
    let (values, sure) = narrowed::<N>(sine(first), sine(second));
    Guess {
        values: Floats::from_bits(values + (x & bits(SIGN))),
        sure,
    }
}

#[inline(always)]
pub(super) fn cos<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    requires { specs.wide_model.IsFew N }
    ensures {
        AreRight N (Where specs.pairs_model.usual_wave (specs.one_lane.cos specs.lanes.binary32)) x.lanes
            result.values.lanes result.sure.lanes
    }
{
    let (first, second) = spread(x.to_bits() & bits(0x7fff_ffff));
    let (values, sure) = narrowed::<N>(cosine(first), cosine(second));
    Guess {
        values: Floats::from_bits(values),
        sure,
    }
}

/// From the bits of an `f32` to those of an estimate.
#[inline(always)]
fn sine(size: Words) -> Words
    ensures { Each λ i. specs.wide_model.IsSine (word size.lanes i) (word result.lanes i) }
{
    let (x, shift) = (widened(size), reals(ODD));
    let shifted = x.mul_add(reals(RATE), shift);
    from_zero(x, shifted, shift - shifted)
}

#[inline(always)]
fn cosine(size: Words) -> Words
    ensures { Each λ i. specs.wide_model.IsCosine (word size.lanes i) (word result.lanes i) }
{
    let (x, shift, half) = (widened(size), reals(ODD), reals(0.5));
    let shifted = x.mul_add(reals(RATE), half) + shift;
    from_zero(x, shifted, shift - shifted + half)
}

/// The wave's zero that is nearest to `x` is at `-back` half turns, and its number is in the low bits of `shifted`.
#[inline(always)]
fn from_zero(x: Reals, shifted: Reals, back: Reals) -> Words
    ensures {
        Each λ i.
            specs.wide_model.FromZero (real x.lanes i) (real shifted.lanes i) (real back.lanes i) (word result.lanes i)
    }
{
    let r = x.mul_add(reals(RATE_LOW), x.mul_add(reals(RATE), back));

    // The polynomial is fitted to sin(pi * r). In this form, its six coefficients take only six operations.
    let moved = r.mul_add(r, reals(-3.5698809792309967));
    let side = moved
        .linear(0.0837988013414261, 0.25833459282657084)
        .mul_add(moved, reals(1.5265544238958346));
    let minus_ratio = side
        .mul_add(side, reals(-1.6878517567230833))
        .mul_add(moved, reals(0.8160649132164757));
    (r * minus_ratio).to_bits() + (shifted.to_bits() << 63)
}
