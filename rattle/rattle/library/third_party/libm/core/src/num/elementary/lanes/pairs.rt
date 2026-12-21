// origin: FreeBSD /usr/src/lib/msun/src/e_logf.c
//
// Conversion to float by Ian Lance Taylor, Cygnus Support, ian@cygnus.com.
//
// ====================================================
// Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
//
// Developed at SunPro, a Sun Microsystems, Inc. business.
// Permission to use, copy, modify, and distribute this
// software is freely granted, provided that this notice
// is preserved.
// ====================================================
// Modified by Anthropic, 2026-12-14

//! The exponentials and logarithms of a vector of `f32`s.
//!
//! A table would be read one lane at a time, and an `f64` would take two lanes, so these use neither. Each scales its
//! function until nearly all of it is a line times a square plus a constant. One or two exact steps give that as a pair
//! of floats, and the other terms are too small for their roundings to matter.

use super::floats::{Bits, Flags, Floats, bits, floats};
use crate::simd::{LaneCount, SupportedLaneCount};

ghost { from Rattle.core.specs.Numbers.Elementary.Models.Floats use Each, flag };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use real, word };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Pairs use AreRight, Where };

/// Results, and the lanes in which they are surely right.
#[derive(Clone, Copy)]
pub(crate) struct Guess<const N: usize>
where
    LaneCount<N>: SupportedLaneCount,
{
    pub(super) values: Floats<N>,
    pub(super) sure: Flags<N>,
}

/// It stands for `high + low`.
#[derive(Clone, Copy)]
struct Pair<const N: usize>
where
    LaneCount<N>: SupportedLaneCount,
{
    high: Floats<N>,
    low: Floats<N>,
}

/// `a * b + c`, where the result less `c` is a float.
#[inline(always)]
fn mul_add_exactly<const N: usize>(a: Floats<N>, b: Floats<N>, c: Floats<N>) -> Pair<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        Each N λ i.
            (real result.high.lanes i, real result.low.lanes i)
            ≡ specs.pairs_model.mul_add_exactly (real a.lanes i) (real b.lanes i) (real c.lanes i)
    }
{
    let high = a.mul_add(b, c);
    Pair {
        high,
        low: a.mul_add(b, c - high),
    }
}

/// `a + b * x + c * x^2`.
#[inline(always)]
fn quadratic<const N: usize>(x: Floats<N>, a: f32, b: f32, c: f32) -> Floats<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { Each N λ i. real result.lanes i ≡ specs.pairs_model.quadratic (real x.lanes i) a b c }
{
    x.mul_add(x.mul_add(floats(c), floats(b)), floats(a))
}

#[inline(always)]
fn cubic<const N: usize>(x: Floats<N>, a: f32, b: f32, c: f32, d: f32) -> Floats<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { Each N λ i. real result.lanes i ≡ specs.pairs_model.cubic (real x.lanes i) a b c d }
{
    x.mul_add(quadratic(x, b, c, d), floats(a))
}

/// `x * (factor + more) + low`, with the most and the least that `more` may be. If both round alike, so does the value.
#[inline(always)]
fn bracketed<const N: usize>(
    x: Floats<N>,
    factor: Floats<N>,
    least: f32,
    most: f32,
    low: Floats<N>,
) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        Each N λ i.
            (real result.values.lanes i, flag result.sure.lanes i)
            ≡ specs.pairs_model.bracketed (real x.lanes i) (real factor.lanes i) least most (real low.lanes i)
    }
{
    let values = x.mul_add(factor, x.mul_add(floats(most), low));
    let others = x.mul_add(factor, x.mul_add(floats(least), low));
    Guess {
        values,
        sure: values.equals(others),
    }
}

/// Adding 2^-80 keeps an argument from being subnormal, since multiplying such a number is very slow.
#[inline(always)]
fn nudged<const N: usize>(x: Floats<N>) -> Floats<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { Each N λ i. real result.lanes i ≡ specs.pairs_model.nudged (real x.lanes i) }
{
    x + floats(8.271806e-25)
}

/// Adding this, 1.5 * 2^23 + 128, rounds to a whole number. The low bits are then the exponent of twice its power of two.
const BIASED: f32 = 12583040.0;

/// The polynomial for e^r is in `line`, which is `START + r / STEP`.
const START: f32 = 0.7042072;
const STEP: f32 = 2.2848337;

#[inline(always)]
pub(super) fn exp<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        AreRight N (Where specs.pairs_model.usual_exp (specs.one_lane.exp specs.lanes.binary32)) x.lanes
            result.values.lanes result.sure.lanes
    }
{
    let (x, shift) = (nudged(x), floats(BIASED));
    let shifted = x.mul_add(floats(1.442695), shift);
    let twos = shifted - shift;
    let rest = twos.mul_add(floats(-0.6931472), x);

    let (line, back) = line_at(rest, 0.43766862);
    let lost = twos.mul_add(floats(1.9046542e-9), back.mul_add(floats(STEP), rest));
    doubled(small_exp(line, back, lost), shifted.to_bits())
}

#[inline(always)]
pub(super) fn exp2<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        AreRight N (Where specs.pairs_model.usual_exp2 (specs.one_lane.exp2 specs.lanes.binary32)) x.lanes
            result.values.lanes result.sure.lanes
    }
{
    let (x, shift) = (nudged(x), floats(BIASED));
    let shifted = x + shift;
    let rest = x - (shifted - shift);

    // In octaves, `STEP` takes two floats.
    let (line, back) = line_at(rest, 0.30336878);
    let octaves = back.mul_add(floats(3.2963183), rest);
    let lost = octaves.mul_add(floats(0.6931472), back * floats(-6.109372e-8));
    doubled(small_exp(line, back, lost), shifted.to_bits())
}

/// `START + rest * rate`, and exactly how far back `START` is from that float.
#[inline(always)]
fn line_at<const N: usize>(rest: Floats<N>, rate: f32) -> (Floats<N>, Floats<N>)
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        Each N λ i.
            (real result.0.lanes i, real result.1.lanes i) ≡ specs.pairs_model.line_at (real rest.lanes i) rate
    }
{
    let start = floats(START);
    let line = rest.mul_add(floats(rate), start);
    (line, start - line)
}

/// Half of e^r, where r is `lost - back * STEP`. A cubic is within 2^-14 of that. Its two factors meet only in the last
/// operation, which multiplies them exactly.
#[inline(always)]
fn small_exp<const N: usize>(line: Floats<N>, back: Floats<N>, lost: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        Each N λ i.
            (real result.values.lanes i, flag result.sure.lanes i)
            ≡ specs.pairs_model.small_exp (real line.lanes i) (real back.lanes i) (real lost.lanes i)
    }
{
    let moved = line - floats(0.39717132);
    let factor = mul_add_exactly(moved, moved, floats(0.6156954));

    // What the cubic leaves has four roots. As a quotient, it needs a term less than as a product.
    let side = back.mul_add(back, floats(-0.011550507));
    let roots = side.mul_add(side, floats(-6.932439e-5));
    let later = roots / cubic(line, 2.3440611, -0.86871296, 0.03579232, 0.011841597);

    // The fit is a little high, so this is already the upper end of the error's range.
    let most = line.mul_add(factor.high.mul_add(lost, factor.low), later);
    let values = line.mul_add(factor.high, most);
    Guess {
        values,
        sure: values.equals(line.mul_add(factor.high, most - floats(6.55e-11))),
    }
}

/// `power * 2^k`, where the low bits of `exponent` are `k + 127`.
#[inline(always)]
fn doubled<const N: usize>(power: Guess<N>, exponent: Bits<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        Each N λ i.
            (real result.values.lanes i, flag result.sure.lanes i)
            ≡ specs.pairs_model.doubled (real power.values.lanes i, flag power.sure.lanes i) (word exponent.lanes i)
    }
{
    Guess {
        values: power.values * Floats::from_bits(exponent << bits(23)),
        sure: power.sure,
    }
}

#[inline(always)]
pub(super) fn ln<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        AreRight N (Where specs.pairs_model.usual_logarithm (specs.one_lane.ln specs.lanes.binary32)) x.lanes
            result.values.lanes result.sure.lanes
    }
{
    logarithm(x.to_bits(), 1.0, -0.67598355, 1.2044335e-8, 1.2106526e-8)
}

#[inline(always)]
pub(super) fn log2<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        AreRight N (Where specs.pairs_model.usual_logarithm (specs.one_lane.log2 specs.lanes.binary32)) x.lanes
            result.values.lanes result.sure.lanes
    }
{
    logarithm(
        x.to_bits(),
        0.6931472,
        -0.97523814,
        4.9114778e-8,
        4.9204502e-8,
    )
}

#[inline(always)]
pub(super) fn log10<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        AreRight N (Where specs.pairs_model.usual_logarithm (specs.one_lane.log10 specs.lanes.binary32)) x.lanes
            result.values.lanes result.sure.lanes
    }
{
    logarithm(
        x.to_bits(),
        2.3025851,
        -0.29357594,
        2.2921949e-8,
        2.2948958e-8,
    )
}

/// The bits of the square root of a half.
const FIRST: u32 = 0x3f35_04f3;

const FIRST_TO_ONE: u32 = 0x3f80_0000 - FIRST;

/// The logarithm of the number with these bits. `factor` undoes the scale of `wide_ln`, and divides by `ln_base`. Its
/// low part is given as a range that is wide enough to cover the pair's error.
#[inline(always)]
fn logarithm<const N: usize>(
    x: Bits<N>,
    ln_base: f32,
    factor: f32,
    least: f32,
    most: f32,
) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        Each N λ i.
            (real result.values.lanes i, flag result.sure.lanes i)
            ≡ specs.pairs_model.logarithm (word x.lanes i) ln_base factor least most
    }
{
    // `twos` is the exponent plus 1.5 * 2^23, where the low bits are a whole number.
    let shifted = x + bits(FIRST_TO_ONE);
    let twos = Floats::from_bits((shifted >> bits(23)) + bits(0x4b3f_ff81));
    let whole = twos.mul_add(floats(-1.0253906), floats(12902400.0));
    let m = Floats::from_bits((shifted & bits(0x7f_ffff)) + bits(FIRST));

    let (Pair { high, low }, lost) = wide_ln(whole, m, ln_base);
    let factor = floats(factor);
    bracketed(high, factor, least, most, low.mul_add(factor, lost))
}

/// `whole - 525 / 512 * log2(m)`, and what it lacks for the rounding of s, which is `(1 - m) / (1 + m)`. That part isn't
/// scaled, and is divided by `ln_base`. At this scale, `(s^2 + 2.958652) * s` is within a part in 2^14 of the series.
#[inline(always)]
fn wide_ln<const N: usize>(whole: Floats<N>, m: Floats<N>, ln_base: f32) -> (Pair<N>, Floats<N>)
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        Each N λ i.
            ((real result.0.high.lanes i, real result.0.low.lanes i), real result.1.lanes i)
            ≡ specs.pairs_model.wide_ln (real whole.lanes i) (real m.lanes i) ln_base
    }
{
    let one = floats(1.0);
    let gap = one - m;
    let s = gap / (m + one);

    // The quotient's remainder, times the slope.
    let remainder = s.mul_add(gap, s.mul_add(floats(-2.0), gap));
    let lost = remainder / s.mul_add(floats(ln_base), floats(-ln_base));

    let inner = mul_add_exactly(s, s, floats(2.958652));
    let outer = mul_add_exactly(s, inner.high, whole);

    // Moving the square gives the later terms a constant one, which is what 2.958652 lacks.
    let moved = s.mul_add(s, floats(5.815821e-6));
    let later = moved.mul_add(
        cubic(moved, -0.013789585, 0.591728, 0.4221528, 0.3488319),
        inner.low,
    );
    let pair = Pair {
        high: outer.high,
        low: s.mul_add(later, outer.low),
    };
    (pair, lost)
}
