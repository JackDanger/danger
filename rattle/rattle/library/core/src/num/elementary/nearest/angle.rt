// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The nearest angle of a point.

use super::estimate::{self, TIGHT};
use super::marks::{HALF_TURN, INFINITE, QUARTER_TURN, SHORT, SIGN, TINY, digits_and_twos};
use super::series::Series;
use super::{arc, unwind};
use crate::intrinsics::{choose_bits, max, min};
use crate::num::elementary::double::from_bits;
use crate::num::elementary::narrow::narrow;

/// The marks of 2^-70 and 2^70.
const SHORTEST: u64 = 0x7720_0000_0000_0000;
const LONGEST: u64 = 0x88a0_0000_0000_0000;

/// Marks this far apart differ by a factor of 2, and of 2^90.
const TWICE: u64 = 0x0020_0000_0000_0000;
const FLATTEST: u64 = 0x0b40_0000_0000_0000;

#[inline]
pub(super) fn atan2(y: f64, x: f64) -> f64
    ensures { specs.elementary.Nearest64 (specs.elementary.atan2 y x) result }
{
    let (up, along) = (y.to_bits(), x.to_bits());
    let (rise, run) = (up % SIGN * 2, along % SIGN * 2);
    if min(rise, run) == 0 || max(rise, run) >= INFINITE {
        return y.atan2(x);
    }
    let size = upper_angle(rise, run, along >= SIGN);
    if up >= SIGN { -size } else { size }
}

#[inline(never)]
pub(in crate::num::elementary) fn narrow_atan2(y: f64, x: f64) -> f32
    ensures { specs.elementary.Nearest32 (specs.elementary.atan2 y x) result }
{
    let (up, along) = (y.to_bits(), x.to_bits());
    let (rise, run) = (up % SIGN * 2, along % SIGN * 2);
    if min(rise, run) == 0 || max(rise, run) >= INFINITE {
        return narrow(y.atan2(x));
    }
    let size = narrow_angle(rise, run, along >= SIGN);
    if up >= SIGN { -size } else { size }
}

/// The nearest `f64` may be a tie between two of `f32`, so it first takes a step toward the angle.
#[inline(always)]
fn narrow_angle(rise: u64, run: u64, is_left: bool) -> f32
    requires positive { specs.marks.IsPositive rise × specs.marks.IsPositive run }
    requires even { (rise % 2 ≡ 0) × (run % 2 ≡ 0) }
    ensures { specs.points.IsNearest32 rise run is_left result }
{
    let mark = any_angle(rise, run, is_left).to_bits() % SIGN * 2;
    if mark % SHORT != 0 {
        return narrow(f64::from_bits(mark / 2));
    }
    if mark == 0 || is_past(rise, run, is_left, mark) {
        return narrow(f64::from_bits(mark / 2 + 1));
    }
    narrow(f64::from_bits(mark / 2 - 1))
}

/// The point is given by the marks of its sides.
#[inline(always)]
fn upper_angle(rise: u64, run: u64, is_left: bool) -> f64
    requires positive { specs.marks.IsPositive rise × specs.marks.IsPositive run }
    requires even { (rise % 2 ≡ 0) × (run % 2 ≡ 0) }
    ensures { specs.points.IsNearest rise run is_left result }
{
    if let Some(angle) = estimated(rise, run, is_left) {
        return angle;
    }
    any_angle(rise, run, is_left)
}

#[inline(never)]
fn any_angle(rise: u64, run: u64, is_left: bool) -> f64
    requires positive { specs.marks.IsPositive rise × specs.marks.IsPositive run }
    requires even { (rise % 2 ≡ 0) × (run % 2 ≡ 0) }
    ensures { specs.points.IsNearest rise run is_left result }
{
    // Both sides are scaled, until the shorter is the shortest that the estimate takes.
    let start = min(rise, run) / TWICE * TWICE;
    let (up, along) = (rise - start, run - start);
    if up >= FLATTEST {
        return f64::from_bits(QUARTER_TURN / 2);
    }
    if along >= FLATTEST && is_left {
        return f64::from_bits(HALF_TURN / 2);
    }
    if start > 0
        && along < FLATTEST
        && let Some(angle) = estimated(up + SHORTEST, along + SHORTEST, is_left)
    {
        return angle;
    }
    f64::from_bits(search(rise, run, is_left))
}

#[inline(always)]
fn estimated(rise: u64, run: u64, is_left: bool) -> Option<f64>
    requires positive { specs.marks.IsPositive rise × specs.marks.IsPositive run }
    requires even { (rise % 2 ≡ 0) × (run % 2 ≡ 0) }
    ensures { (angle : _) → result ≡ Some angle → specs.points.IsNearest rise run is_left angle }
{
    if is_moderate(rise, run) {
        let sum = arc::atan2(from_bits(rise / 2), from_bits(run / 2), is_left);
        if estimate::is_clear(sum, TIGHT) {
            return Some(choose_bits(sum.high));
        }
    }
    None
}

#[inline(always)]
fn is_moderate(rise: u64, run: u64) -> bool
    ensures { result ≡ true → specs.points.IsModerate rise run }
{
    min(rise, run) >= SHORTEST && max(rise, run) <= LONGEST && run <= rise + FLATTEST
}

#[inline(never)]
fn search(rise: u64, run: u64, is_left: bool) -> u64
    requires { specs.marks.IsPositive rise × specs.marks.IsPositive run }
    ensures { specs.marks.IsBetween (specs.points.angle rise run is_left) result }
{
    let mut bits = min(guess(rise, run, is_left).to_bits(), INFINITE / 2);
    while bits < INFINITE / 2 && is_past(rise, run, is_left, bits * 2 + 1) {
        bits += 1;
    }
    while bits > 0 && !is_past(rise, run, is_left, bits * 2 - 1) {
        bits -= 1;
    }
    bits
}

/// A poor guess only costs time. A very flat angle is all but its slope.
#[inline(always)]
fn guess(rise: u64, run: u64, is_left: bool) -> f64 {
    if !is_left && run.saturating_sub(rise) >= FLATTEST {
        return choose_bits(from_bits(rise / 2) / from_bits(run / 2));
    }
    let along = if is_left { run / 2 + SIGN } else { run / 2 };
    f64::from_bits(rise / 2).atan2(f64::from_bits(along))
}

fn is_past(rise: u64, run: u64, is_left: bool, mark: u64) -> bool
    requires { specs.marks.IsPositive rise × specs.marks.IsPositive run × (0 < mark) }
    ensures { specs.marks.Exceeds result (specs.points.angle rise run is_left) mark }
{
    if mark >= HALF_TURN {
        return false;
    }
    if mark < TINY {
        return is_left | is_steeper(rise, run, mark);
    }
    if is_left {
        return unwind::exceeds(mark, (Series::Sin, run), (Series::NegCos, rise));
    }
    unwind::exceeds(mark, (Series::Cos, rise), (Series::Sin, run))
}

/// Whether the slope is above a tiny mark. No slope lies between such a mark and its tangent.
fn is_steeper(rise: u64, run: u64, mark: u64) -> bool
    ensures { result ≡ specs.points.is_steeper rise run mark }
{
    let ((y, y_twos), (x, x_twos)) = (digits_and_twos(rise), digits_and_twos(run));
    let (tie, twos) = digits_and_twos(mark);
    if y_twos + 1075 < twos + x_twos {
        return false;
    }
    tie as u128 * x as u128 >> min(y_twos + 1075 - (twos + x_twos), 127) < y as u128
}
