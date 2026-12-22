//===-- Collection of utils for atan/atan2 ----------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The estimates of the arcs, as in `estimate`.

use super::estimate::quotient;
use crate::hint::select_unpredictable;
use crate::intrinsics::abs;
use crate::num::elementary::common::WHOLE;
use crate::num::elementary::double::{Double, to_bits};
use crate::num::elementary::exact::{Real, product};
use crate::num::elementary::tables::angles::mark;

const MARKS: Real = 128.0;

#[inline(always)]
pub(super) fn atan(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.atan x }
{
    let size = angle(Double::exactly(abs(x)), Double::exactly(1.0));
    by_sign(x, opposite(size), size)
}

#[inline(always)]
pub(super) fn asin(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.asin x }
{
    let size = angle(Double::exactly(abs(x)), other_side(abs(x)));
    by_sign(x, opposite(size), size)
}

#[inline(always)]
pub(super) fn acos(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.acos x }
{
    let acute = angle(other_side(abs(x)), Double::exactly(abs(x)));
    by_sign(x, obtuse(acute), acute)
}

#[inline(always)]
pub(super) fn atan2(rise: Real, run: Real, is_left: bool) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.atan2 rise run is_left }
{
    let acute = angle(Double::exactly(rise), Double::exactly(run));
    let other = obtuse(acute);
    Double::new(
        select_unpredictable(is_left, other.high, acute.high),
        select_unpredictable(is_left, other.low, acute.low),
    )
}

#[inline(always)]
fn obtuse(acute: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.obtuse (acute.high, acute.low) }
{
    Double::new(3.141592653589793, 1.2246467991473532e-16).add(opposite(acute))
}

/// The root of `1 - x^2`, which is `(1 - x) + (1 - x) * x`.
#[inline(always)]
fn other_side(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.other_side x }
{
    let less = Double::normalized(1.0, -x);
    let (more, error) = product(less.high, x);
    let square = Double::normalized(less.high, more);
    let root = square.high.sqrt();
    let small = less.low.mul_add(x, less.low) + (error + square.low);
    Double::new(
        root,
        (root.mul_add(-root, square.high) + small) / (root + root),
    )
}

/// The angle of a point in the first quadrant. Turning it back by a nearby angle of the table leaves a small slope.
#[inline(always)]
fn angle(y: Double, x: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.angle (y.high, y.low) (x.high, x.low) }
{
    let shifted = (y.high / (x.high + y.high)).mul_add(MARKS, WHOLE);
    let rise = shifted - WHOLE;
    let run = MARKS - rise;
    let slope = quotient(blend(y, run, x, -rise), blend(x, run, y, rise));
    mark(to_bits(shifted)).add(small_angle(slope))
}

#[inline(always)]
fn small_angle(slope: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.small_angle (slope.high, slope.low) }
{
    let square = slope.high * slope.high;
    let lower = square.mul_add(0.2, -0.3333333333333333);
    let upper = square.mul_add(0.1111111111111111, -0.14285714285714285);
    let fourth = square * square;
    let small = (fourth - square).mul_add(slope.low, slope.low);
    Double::new(
        slope.high,
        (square * slope.high).mul_add(fourth.mul_add(upper, lower), small),
    )
}

/// `a * p + b * q`, in parts that may overlap.
#[inline(always)]
fn blend(a: Double, p: Real, b: Double, q: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.blend (a.high, a.low) p (b.high, b.low) q }
{
    let (first, second) = (product(a.high, p), product(b.high, q));
    let highs = Double::sum(first.0, second.0);
    Double::new(
        highs.high,
        highs.low + (a.low.mul_add(p, first.1) + b.low.mul_add(q, second.1)),
    )
}

#[inline]
fn opposite(x: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.double.neg (x.high, x.low) }
{
    Double::new(-x.high, -x.low)
}

#[inline]
fn by_sign(x: Real, below: Double, above: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_estimate_model.by_sign x (below.high, below.low) (above.high, above.low) }
{
    Double::new(
        select_unpredictable(x < 0.0, below.high, above.high),
        select_unpredictable(x < 0.0, below.low, above.low),
    )
}
