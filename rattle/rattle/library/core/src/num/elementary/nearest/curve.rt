// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The curves from which each function and its inverse are read.

use super::marks::{
    FORTY, HALF_TURN, HUGE, INFINITE, ONE, QUARTER_TURN, SMALL, STEEP, TINY, TWENTY,
    digits_and_twos,
};
use super::series::Series;
use super::{rough, unwind};
use crate::intrinsics::min;
use crate::marker::Model;

/// 2^108, from which `rough` can't tell a number from 1 more.
const LARGE: u64 = 0x8d60_0000_0000_0000;

/// A curve has a branch for each sign, which takes the size `t` of an argument to the size of its value.
#[derive(Clone, Copy)]
pub(super) enum Curve {
    Exp,
    ExpM1,
    Tanh,
    // These serve only for their inverses.
    Sin,
    Cos,
    Tan,
}

impl Model for Curve {
    ghost Value = { specs.curves.Curve };
    ghost Exp = { specs.curves.of_exp };
    ghost ExpM1 = { specs.curves.of_exp_m1 };
    ghost Tanh = { specs.curves.of_tanh };
    ghost Sin = { specs.curves.of_sin };
    ghost Cos = { specs.curves.of_cos };
    ghost Tan = { specs.curves.of_tan };
}

impl Curve {
    /// Below this, a curve through 0 and its inverse both round to their argument.
    pub(super) fn bend(self) -> u64
        ensures { result ≡ specs.curves.bend self }
    {
        match self {
            Curve::ExpM1 => TINY,
            _ => SMALL,
        }
    }

    /// The inverse never reaches this `t`. From it on, the curve's rounding stays the same, unless it is of an angle.
    pub(super) fn end(self, is_negative: bool) -> u64
        ensures { result ≡ specs.curves.end self is_negative }
    {
        match self {
            Curve::ExpM1 if is_negative => FORTY,
            Curve::Exp | Curve::ExpM1 => HUGE,
            Curve::Tanh => TWENTY,
            Curve::Sin | Curve::Tan => QUARTER_TURN,
            Curve::Cos => HALF_TURN,
        }
    }

    /// From this value on, the inverse is special, or its rounding stays the same.
    pub(super) fn ceiling(self, is_negative: bool) -> u64
        ensures { result ≡ specs.curves.ceiling self is_negative }
    {
        match self {
            Curve::Exp | Curve::ExpM1 if !is_negative => INFINITE,
            Curve::Tan => STEEP,
            _ => ONE,
        }
    }

    pub(super) fn falls(self, is_negative: bool) -> bool
        ensures { result ≡ specs.curves.falls self is_negative }
    {
        match self {
            Curve::Exp => is_negative,
            Curve::Cos => !is_negative,
            _ => false,
        }
    }

    fn fraction(self, is_negative: bool) -> (Series, Series)
        ensures { result ≡ specs.curves.fraction self is_negative }
    {
        match (self, is_negative) {
            (Curve::Exp, false) => (Series::Exp, Series::One),
            (Curve::Exp, true) => (Series::One, Series::Exp),
            (Curve::ExpM1, false) => (Series::ExpM1, Series::One),
            (Curve::ExpM1, true) => (Series::ExpM1, Series::Exp),
            (Curve::Tanh, _) => (Series::Sinh, Series::Cosh),
            (Curve::Sin, _) => (Series::Sin, Series::One),
            (Curve::Cos, false) => (Series::Cos, Series::One),
            (Curve::Cos, true) => (Series::NegCos, Series::One),
            (Curve::Tan, _) => (Series::Sin, Series::Cos),
        }
    }

    /// Whether `rough` can compare the curve with that value.
    fn is_exp(self, is_negative: bool, value: u64) -> bool
        ensures { result ≡ specs.curves.is_exp self is_negative value }
    {
        match self {
            Curve::Exp => true,
            Curve::ExpM1 => value >= TINY && (value < ONE || !is_negative),
            _ => false,
        }
    }

    /// The digits and twos of the exponential where the curve has that value.
    fn exponential(self, is_negative: bool, value: u64) -> (u128, u64)
        requires { specs.curves.is_exp self is_negative value ≡ true }
        ensures same { result ≡ specs.curves.exponential self is_negative value }
        ensures small { result.1 < 2048 }
    {
        let (digits, twos) = digits_and_twos(value);
        match self {
            Curve::ExpM1 if value < LARGE => beside_one(is_negative, digits, twos),
            _ => (digits as u128, twos),
        }
    }

    /// Below 0 the exponential falls, whether or not the curve does.
    fn turned(self, is_negative: bool, is_greater: bool) -> bool
        ensures { result ≡ specs.curves.turned self is_negative is_greater }
    {
        is_greater != (is_negative && !self.falls(is_negative))
    }

    /// Whether the value at the mark `t` is above the mark `value`.
    pub(super) fn exceeds(self, is_negative: bool, t: u64, value: u64) -> bool
        requires { specs.curves.IsOn self is_negative t × specs.marks.IsPositive value }
        ensures { specs.series.HasSign result (specs.curves.gap self is_negative t value) }
    {
        if self.is_exp(is_negative, value)
            && let Some(it) = rough::exp_exceeds(
                is_negative,
                t,
                self.exponential(is_negative, value),
            )
        {
            return self.turned(is_negative, it);
        }
        let (top, bottom) = self.fraction(is_negative);
        unwind::exceeds(t, (top, ONE), (bottom, value))
    }
}

/// 1 plus or minus a mark. It is exact, though that is left to the caller's proof.
fn beside_one(is_below: bool, digits: u64, twos: u64) -> (u128, u64)
    requires { (968 ≤ twos) × (twos < 1130) }
    ensures same { result ≡ specs.curves.beside_one is_below digits twos }
    ensures small { result.1 < 2048 }
{
    let least = min(twos, 1075);
    let (one, size): (u128, u128) = (1 << 1075 - least, (digits as u128) << twos - least);
    if is_below {
        return (one.saturating_sub(size), least);
    }
    (one.saturating_add(size), least)
}
