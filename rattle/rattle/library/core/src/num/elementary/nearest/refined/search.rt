// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the nearest float by comparing the value with the ties around a guess.

use super::compare::{Circular, circular, hyperbolic, power};
use super::{estimate, gap, last};
use crate::intrinsics::min;
use crate::marker::Model;
use crate::num::elementary::nearest::marks::{
    HUGE, INFINITE, NARROW, ONE, SHORT, SIGN, SMALL, STEEP,
};

const TWO: u64 = 0x8000_0000_0000_0000;
const TEN: u64 = 0x8048_0000_0000_0000;

/// The marks of 2^-64 and 2^64. With an exponent outside these, a power rounds to 0, 1 or infinity.
const LEAST_EXPONENT: u64 = 0x77e0_0000_0000_0000;
const MOST_EXPONENT: u64 = 0x87e0_0000_0000_0000;

/// That of 1080, which does as much for a power of two.
const MOST_TWOS: u64 = 0x8121_c000_0000_0000;

#[derive(Clone, Copy)]
pub(in crate::num::elementary) enum Function {
    /// Of the exponent, with this base.
    Power(f64),
    Exp2,
    Log2,
    Log10,
    Sinh,
    Cosh,
    Asinh,
    Acosh,
    Sin,
    Cos,
    Tan,
}

impl Model for Function {
    ghost Value = { specs.refined.Function };
    ghost Power = { specs.refined.of_power };
    ghost Exp2 = { specs.refined.of_exp2 };
    ghost Log2 = { specs.refined.of_log2 };
    ghost Log10 = { specs.refined.of_log10 };
    ghost Sinh = { specs.refined.of_sinh };
    ghost Cosh = { specs.refined.of_cosh };
    ghost Asinh = { specs.refined.of_asinh };
    ghost Acosh = { specs.refined.of_acosh };
    ghost Sin = { specs.refined.of_sin };
    ghost Cos = { specs.refined.of_cos };
    ghost Tan = { specs.refined.of_tan };
}

impl Function {
    /// The guess is the ordinary method's result, so it has the right sign, and every special case.
    #[inline(never)]
    pub(super) fn refine(self, x: f64, guess: f64) -> f64
        requires held { specs.refined.IsHeld self }
        requires near { specs.elementary.Near64 (specs.refined.outcome self x) guess }
        ensures { specs.refined.IsRefined self x result }
    {
        if self.is_odd() && mark(x) < SMALL {
            return x;
        }
        if guess.is_nan() || !self.is_open(mark(x)) {
            return guess;
        }
        if let Some(size) = self.unsigned_estimate(x) {
            return size.copysign(guess);
        }
        f64::from_bits(self.search(x, guess.to_bits() % SIGN)).copysign(guess)
    }

    pub(super) fn is_odd(self) -> bool
        ensures { result ≡ specs.refined.is_odd self }
    {
        match self {
            Function::Sinh | Function::Asinh | Function::Sin | Function::Tan => true,
            _ => false,
        }
    }

    fn is_inverse(self) -> bool
        ensures { result ≡ specs.refined.is_inverse self }
    {
        match self {
            Function::Log2 | Function::Log10 | Function::Asinh | Function::Acosh => true,
            _ => false,
        }
    }

    /// Whether a guess can be wrong at an argument of this size.
    pub(super) fn is_open(self, size: u64) -> bool
        ensures { result ≡ specs.refined.is_open self size }
    {
        match self {
            Function::Power(base) => has_logarithm(mark(base))
                && is_within(size, LEAST_EXPONENT, MOST_EXPONENT),
            Function::Exp2 => is_within(size, LEAST_EXPONENT, MOST_TWOS),
            Function::Log2 | Function::Log10 => has_logarithm(size),
            Function::Acosh => is_within(size, ONE + 2, INFINITE),
            Function::Sinh | Function::Cosh => is_within(size, SMALL, HUGE),
            _ => is_within(size, SMALL, INFINITE),
        }
    }

    /// The first estimate leaves out a negative base.
    fn unsigned_estimate(self, x: f64) -> Option<f64>
        requires { specs.refined.IsHeld self }
        ensures { specs.refined.MayRound (specs.refined.answer self x) result }
    {
        let Function::Power(base) = self else {
            return None
        };
        estimate::powf(base.abs(), x)
    }

    /// The bits of the float nearest to the value's size. A poor guess only costs time.
    fn search(self, x: f64, guess: u64) -> u64
        requires { specs.refined.IsAsked self x }
        ensures { specs.refined.IsFound (specs.refined.is_sure self) (specs.refined.answer self x) result }
    {
        let mut bits = min(guess, INFINITE / 2);
        while bits < INFINITE / 2 && self.rounds_above(x, bits) {
            bits += 1;
        }
        while bits > 0 && !self.rounds_above(x, bits - 1) {
            bits -= 1;
        }
        bits
    }

    fn rounds_above(self, x: f64, bits: u64) -> bool
        requires { specs.refined.IsAsked self x × (bits < 0x7ff0000000000000) }
        ensures { specs.refined.IsPast (specs.refined.is_sure self) result (specs.refined.answer self x) bits }
    {
        let tie = bits * 2 + 1;
        if let Some(it) = self.exceeds(x, tie) {
            return it;
        }
        if let Some(it) = self.exceeds_at_last(x, tie) {
            return it;
        }
        bits % 2 == 1
    }

    #[inline(never)]
    fn exceeds_at_last(self, x: f64, tie: u64) -> Option<bool>
        requires asked { specs.refined.IsAsked self x }
        requires close { specs.refined.IsClose (specs.refined.answer self x) tie }
        ensures { specs.refined.Settles (specs.refined.is_sure self) (specs.refined.answer self x) tie result }
    {
        let (is_negative, size) = (x.is_sign_negative(), mark(x));
        match self {
            Function::Exp2 => last::power(false, is_negative, size, tie),
            Function::Log2 => flipped(size > ONE, last::power(false, size < ONE, tie, size)),
            Function::Log10 => flipped(size > ONE, last::power(true, size < ONE, tie, size)),
            Function::Sinh => Some(last::hyperbolic(false, size, tie)),
            Function::Cosh => Some(last::hyperbolic(true, size, tie)),
            Function::Asinh => Some(!last::hyperbolic(false, tie, size)),
            Function::Acosh => Some(!last::hyperbolic(true, tie, size)),
            _ => None,
        }
    }

    /// Whether the value's size is above the mark. It is `None` if they are equal, and may be if they agree to 1,000
    /// bits.
    pub(super) fn exceeds(self, x: f64, value: u64) -> Option<bool>
        requires { specs.refined.IsAsked self x × specs.marks.IsPositive value }
        ensures { specs.refined.Places 64 (specs.refined.answer self x) value result }
    {
        if self.is_inverse() && !is_within(value, NARROW, STEEP) {
            return Some(value < NARROW);
        }
        if self.is_exact_power(x, value) {
            return None;
        }
        if let Some(it) = self.compare::<2>(x, value) {
            return Some(it);
        }
        if let Some(it) = self.compare::<4>(x, value) {
            return Some(it);
        }
        self.compare::<64>(x, value)
    }

    #[inline(always)]
    fn is_exact_power(self, x: f64, value: u64) -> bool
        requires { specs.refined.IsAsked self x × specs.marks.IsPositive value }
        ensures { result ≡ true → specs.refined.Places 64 (specs.refined.answer self x) value None }
    {
        let Function::Power(base) = self else {
            return false
        };

        // Only an exponent of a few digits can give a mark.
        let size = mark(x);
        if size % SHORT != 0 {
            return false;
        }
        gap::is_exact(mark(base), x.is_sign_negative(), size, value)
    }

    fn compare<const N: usize>(self, x: f64, value: u64) -> Option<bool>
        requires count { specs.fractions.IsCount N }
        requires asked { specs.refined.IsAsked self x × specs.refined.IsReached self value }
        ensures { specs.refined.Places N (specs.refined.answer self x) value result }
    {
        let (is_negative, size) = (x.is_sign_negative(), mark(x));
        match self {
            Function::Power(base) => power::<N>(mark(base), is_negative, size, value),
            Function::Exp2 => power::<N>(TWO, is_negative, size, value),
            Function::Log2 => flipped(size > ONE, power::<N>(TWO, size < ONE, value, size)),
            Function::Log10 => flipped(size > ONE, power::<N>(TEN, size < ONE, value, size)),
            Function::Sinh => hyperbolic::<N>(false, size, value),
            Function::Cosh => hyperbolic::<N>(true, size, value),
            Function::Asinh => flipped(true, hyperbolic::<N>(false, value, size)),
            Function::Acosh => flipped(true, hyperbolic::<N>(true, value, size)),
            Function::Sin => circular::<N>(Circular::Sin, size, value),
            Function::Cos => circular::<N>(Circular::Cos, size, value),
            Function::Tan => circular::<N>(Circular::Tan, size, value),
        }
    }
}

#[inline]
pub(super) fn mark(x: f64) -> u64
    ensures { result ≡ specs.roots.mark_of x }
{
    x.to_bits() % SIGN * 2
}

#[inline]
fn is_within(mark: u64, start: u64, end: u64) -> bool
    ensures { result ≡ specs.refined.is_within mark start end }
{
    start <= mark && mark < end
}

/// Whether its logarithm is finite, and isn't 0.
#[inline]
fn has_logarithm(mark: u64) -> bool
    ensures { result ≡ specs.refined.has_logarithm mark }
{
    is_within(mark, 1, INFINITE) && mark != ONE
}

#[inline]
fn flipped(flips: bool, order: Option<bool>) -> Option<bool>
    ensures { result ≡ specs.comparisons.flipped flips order }
{
    match order {
        Some(it) => Some(it != flips),
        None => None,
    }
}
