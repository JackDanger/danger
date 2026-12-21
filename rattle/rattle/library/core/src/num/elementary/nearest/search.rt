// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the nearest float by comparing the value with the points halfway between floats.

use super::curve::Curve;
use super::marks::{HUGE, INFINITE, NARROW, ONE, SIGN, TINY};
use crate::intrinsics::min;

#[inline(never)]
pub(super) fn exp(x: f64) -> f64
    ensures { specs.elementary.Nearest64 (specs.elementary.exp x) result }
{
    let bits = x.to_bits();
    let (is_negative, mark) = (bits >= SIGN, bits % SIGN * 2);
    if mark > INFINITE {
        return x;
    }
    if mark < TINY {
        return 1.0;
    }
    if mark >= HUGE {
        return f64::from_bits(if is_negative { 0 } else { INFINITE / 2 });
    }
    f64::from_bits(search(Curve::Exp, false, is_negative, mark, x.exp().to_bits()))
}

#[inline(never)]
pub(super) fn ln(x: f64) -> f64
    ensures { specs.elementary.Nearest64 (specs.elementary.ln x) result }
{
    let (bits, guess) = (x.to_bits(), x.ln());
    if bits == 0 || bits >= INFINITE / 2 {
        return guess;
    }
    if bits == ONE / 2 {
        return 0.0;
    }
    let is_negative = bits < ONE / 2;
    let size = f64::from_bits(search(
        Curve::Exp,
        true,
        is_negative,
        bits * 2,
        guess.to_bits() % SIGN,
    ));
    if is_negative { -size } else { size }
}

#[inline(never)]
pub(super) fn acos(x: f64) -> f64
    ensures { specs.elementary.Nearest64 (specs.elementary.acos x) result }
{
    let (bits, guess) = (x.to_bits(), x.acos());
    let (is_negative, mark) = (bits >= SIGN, bits % SIGN * 2);
    if mark < NARROW || mark >= ONE {
        return guess;
    }
    f64::from_bits(search(Curve::Cos, true, is_negative, mark, guess.to_bits()))
}

/// For a function that is nearly `x` for a small `x`. The guess is right wherever the result is special or saturated.
#[inline(never)]
pub(super) fn through_zero(curve: Curve, is_inverse: bool, x: f64, guess: f64) -> f64
    requires { specs.curves.IsThroughZero curve is_inverse × specs.elementary.Near64 (specs.curves.outcome curve is_inverse x) guess }
    ensures { specs.elementary.Nearest64 (specs.curves.outcome curve is_inverse x) result }
{
    let bits = x.to_bits();
    let (is_negative, mark) = (bits >= SIGN, bits % SIGN * 2);
    if mark < curve.bend() {
        return x;
    }
    let limit = if is_inverse {
        curve.ceiling(is_negative)
    } else {
        curve.end(is_negative)
    };
    if mark >= limit {
        return guess;
    }
    let size = f64::from_bits(search(curve, is_inverse, is_negative, mark, guess.to_bits() % SIGN));
    if is_negative { -size } else { size }
}

/// The bits of the float nearest to the value's size. A poor guess only costs time.
fn search(curve: Curve, is_inverse: bool, is_negative: bool, argument: u64, guess: u64) -> u64
    requires { specs.curves.IsAsked curve is_inverse is_negative argument }
    ensures { specs.marks.IsBetween (specs.curves.answer curve is_inverse is_negative argument) result }
{
    let mut bits = min(guess, INFINITE / 2);
    while bits < INFINITE / 2 && is_past(curve, is_inverse, is_negative, argument, bits * 2 + 1) {
        bits += 1;
    }
    while bits > 0 && !is_past(curve, is_inverse, is_negative, argument, bits * 2 - 1) {
        bits -= 1;
    }
    bits
}

fn is_past(curve: Curve, is_inverse: bool, is_negative: bool, argument: u64, mark: u64) -> bool
    requires { specs.curves.IsAsked curve is_inverse is_negative argument × specs.marks.IsPositive mark }
    ensures { specs.marks.Exceeds result (specs.curves.answer curve is_inverse is_negative argument) mark }
{
    if !is_inverse {
        return curve.exceeds(is_negative, argument, mark);
    }
    if mark < TINY {
        return true;
    }
    if mark >= curve.end(is_negative) {
        return false;
    }
    curve.exceeds(is_negative, mark, argument) == curve.falls(is_negative)
}
