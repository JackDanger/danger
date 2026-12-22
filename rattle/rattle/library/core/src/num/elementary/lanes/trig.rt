// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The main paths of `../trig.rt`, on four lanes. Unless all the angles are small, each takes both the
//! path of a small angle and that of a large one.

use super::four::{Reals, Words, reals, words};
use crate::num::MaybeNan;
use crate::num::elementary::common::WHOLE;
use crate::num::elementary::tables::sine::mark;
use crate::num::elementary::trig::{CLOSE, SMALL, TINY};

ghost {
  from Rattle.core.specs.Numbers.Elementary.Models.Four use
    Computes, Each, Marks, Passes, lane, real, word
};
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Pairs use test_bit };

/// A huge angle is found later, so that small ones don't pay for that test.
#[inline(always)]
pub(super) fn any_angle(x: Reals) -> u64
    ensures { Passes specs.four.any_angle x.lanes result }
{
    0b1111
}

#[inline(always)]
pub(super) fn sin(x: Reals) -> (Reals, u64)
    ensures { Computes specs.four.any_angle specs.trig_model.sin x.lanes result.0.lanes result.1 }
{
    let small = x
        .abs()
        .if_below(reals(MaybeNan::new(TINY)), x, small_sin(x));
    unless_small(x, (x.to_bits() >> 63) << 6, small)
}

#[inline(always)]
pub(super) fn cos(x: Reals) -> (Reals, u64)
    ensures { Computes specs.four.any_angle specs.trig_model.cos x.lanes result.0.lanes result.1 }
{
    let small = x
        .abs()
        .if_below(reals(MaybeNan::new(TINY)), reals(1.0), small_cos(x));
    unless_small(x, words(32), small)
}

#[inline(always)]
fn small_sin(x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.trig_model.small_sin (real x.lanes i) }
{
    let square = x * x;
    let fourth = square * square;
    let lower = square.linear(0.008333333333331772, -0.16666666666666666);
    let upper = fourth.mul_add(
        reals(-2.5019276577712733e-8),
        square.linear(2.7557293671674703e-6, -0.00019841269831944177),
    );
    (square * x).mul_add(fourth.mul_add(upper, lower), x)
}

#[inline(always)]
fn small_cos(x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.trig_model.small_cos (real x.lanes i) }
{
    let square = x * x;
    let fourth = square * square;
    let lower = square.linear(0.041666666666654695, -0.49999999999999994);
    let upper = fourth.mul_add(
        reals(-2.7518477437507335e-7),
        square.linear(2.48015603127515e-5, -0.0013888888880327474),
    );
    square.mul_add(fourth.mul_add(upper, lower), reals(1.0))
}

/// The sine of the angle's size plus `more` steps, or `small` where the angle is small.
#[inline(always)]
fn unless_small(x: Reals, more: Words, small: Reals) -> (Reals, u64)
    ensures {
        Marks result.1 λ i.
            real result.0.lanes i ≡ specs.four.unless_small (lane x.lanes i) (word more.lanes i) (real small.lanes i)
    }
{
    let (size, limit) = (x.abs(), reals(MaybeNan::new(SMALL)));
    let smalls = size.where_below(limit);
    if smalls == 0b1111 {
        return (small, smalls);
    }

    // A huge angle needs more of pi.
    let moderate = size.where_below(reals(1e8));
    if is_few(moderate) {
        return (x, 0);
    }

    let shifted = size.linear(20.371832715762604, WHOLE);
    let back = reals(WHOLE) - shifted;
    let high = back.mul_add(reals(0.04908738521234052), size);

    // So does one that is close to a quarter turn.
    let steps = shifted.to_bits();
    let usual = moderate & where_apart(smalls, steps, high);
    if usual == 0 {
        return (x, 0);
    }

    let large = sine(steps + more, high, back * reals(1.9135106236677394e-18));
    (limit.if_at_most(size, large, small), usual)
}

/// A single lane is quicker alone.
#[inline(always)]
fn is_few(lanes: u64) -> bool {
    lanes.count_ones() < 2
}

/// The angles that are small, or far from their mark, or whose mark is no quarter turn, which is 32 steps.
#[inline(always)]
fn where_apart(smalls: u64, steps: Words, rest: Reals) -> u64
    ensures {
        Marks result λ i. specs.four.is_apart (test_bit smalls i) (word steps.lanes i) (real rest.lanes i) ≡ true
    }
{
    let apart = reals(CLOSE).where_at_most(rest.abs()) | smalls;
    if apart == 0b1111 {
        return apart;
    }
    apart | words(0).where_below(steps << 59)
}

#[inline(always)]
fn sine(steps: Words, high: Reals, low: Reals) -> Reals
    ensures {
        Each λ i.
            real result.lanes i
            ≡ specs.trig_model.rounded (specs.trig_model.sine (word steps.lanes i, (real high.lanes i, real low.lanes i)))
    }
{
    let (a, b, c, d) = steps.parts();
    let (a, b, c, d) = (mark(a), mark(b), mark(c), mark(d));
    let sin_high = Reals::of(a.0.high, b.0.high, c.0.high, d.0.high);
    let sin_low = Reals::of(a.0.low, b.0.low, c.0.low, d.0.low);
    let cos_high = Reals::of(a.1.high, b.1.high, c.1.high, d.1.high);
    let cos_low = Reals::of(a.1.low, b.1.low, c.1.low, d.1.low);

    let r = high + low;
    let (rough, square) = (high * high, r * r);
    let even = square.mul_add(
        rough.linear(-0.001388859117542567, 0.04166666665588282),
        reals(-0.4999999999999989),
    );
    let odd = square.mul_add(
        rough.linear(-0.0001984094056255432, 0.008333333332149286),
        reals(-0.16666666666666655),
    );
    let (even, odd) = (square * even, (square * r).mul_add(odd, low));

    let head = cos_high.mul_add(high, sin_high);
    let lost = cos_high.mul_add(high, sin_high - head);
    let lows = cos_low.mul_add(high, sin_low);
    head + (cos_high.mul_add(odd, lost) + sin_high.mul_add(even, lows))
}
