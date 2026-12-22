//===-- Range reduction for double precision sin/cos/tan -*- C++ --------*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The sine and the cosine of angles that aren't huge.

use super::Attempt;
use super::fitted::Fitted;
use super::vector::{Constant, WHOLE};

/// Past this, an angle next to a zero would need more of pi.
const LARGEST: Constant = (32768.0, 1e9);

const PER_HALF_TURN: Constant = (0.31830987, 0.3183098861837907);

/// Pi is the sum of three parts.
const PI_HIGH: Constant = (3.1415925, 3.141592653589793);
const PI_MIDDLE: Constant = (1.509958e-7, 1.2246467991473532e-16);
const PI_LOW: Constant = (-3.430249e-15, -2.9947698097183397e-33);

const MINUS_PI_HIGH: Constant = (-PI_HIGH.0, -PI_HIGH.1);

#[inline(always)]
pub(super) fn sin<V: Fitted>(x: V) -> Attempt<V>
    ensures { specs.vectors.Attempts V-Vector.it specs.faithful_model.sin_attempt x result.values result.missed }
{
    let shifted = x.mul_add(V::all(PER_HALF_TURN), V::all(WHOLE));
    let count = shifted - V::all(WHOLE);
    let (rest, excess) = turned_back(count, count.mul_add(V::all(MINUS_PI_HIGH), x));
    Attempt {
        values: small_sin(rest, excess).flipped(shifted),
        missed: x.beyond(LARGEST),
    }
}

#[inline(always)]
pub(super) fn cos<V: Fitted>(x: V) -> Attempt<V>
    ensures { specs.vectors.Attempts V-Vector.it specs.faithful_model.cos_attempt x result.values result.missed }
{
    let shifted = (x + V::all((1.5707964, 1.5707963267948966))).mul_add(
        V::all(PER_HALF_TURN),
        V::all(WHOLE),
    );
    let count = shifted - V::all(WHOLE) - V::all((0.5, 0.5));

    // Here a small angle gets larger, so this is rounded.
    let rough = count.mul_add(V::all(MINUS_PI_HIGH), x);
    let gained = count.mul_add(V::all(PI_HIGH), rough) - x;
    let (rest, excess) = turned_back(count, rough);
    Attempt {
        values: small_sin(rest, excess + gained).flipped(shifted),
        missed: x.beyond(LARGEST),
    }
}

/// Takes the rest of so many half turns from an angle that has lost their high part. The first result is too large by
/// the second.
#[inline(always)]
fn turned_back<V: Fitted>(count: V, rough: V) -> (V, V)
    ensures rest { specs.vectors.OfBoth V-Vector.it specs.faithful_model.rest count rough result.0 }
    ensures excess { specs.vectors.OfBoth V-Vector.it specs.faithful_model.excess count rough result.1 }
{
    // If this were fused, `rest - rough` wouldn't be exact next to a zero.
    let rest = rough - count * V::all(PI_MIDDLE);
    let excess = count.mul_add(V::all(PI_MIDDLE), rest - rough);
    (rest, count.mul_add(V::all(PI_LOW), excess))
}

/// The sine of `r - excess`, which is about a quarter turn at most.
#[inline(always)]
fn small_sin<V: Fitted>(r: V, excess: V) -> V
    ensures { specs.vectors.OfBoth V-Vector.it specs.faithful_model.small_sin r excess result }
{
    // Most of `sin(r) / r` is `1 - r^2 / 8`, whose rounding error is found exactly.
    let (one, eighth) = (V::all((1.0, 1.0)), r * V::all((-0.125, -0.125)));
    let high = eighth.mul_add(r, one);
    let square = r * r;
    let low = square.mul_add(square.sine_curve(), eighth.mul_add(r, one - high));

    let minus_cosine = square.mul_add(V::all((0.41, 0.41)), V::all((-1.0, -1.0)));
    r.mul_add(high, r.mul_add(low, excess * minus_cosine))
}
