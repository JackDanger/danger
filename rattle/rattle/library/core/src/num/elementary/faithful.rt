// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Quicker functions of vectors, which may give either of the two floats around the value.
//!
//! Each is one straight line with no table, for both widths and any number of lanes. A lane outside that line's range
//! gets the function of one float, so no lane's result depends on another's.

mod exp;
mod fitted;
mod log;
mod power;
mod tanh;
mod trig;
mod vector;

use super::lanes::two::{OfTwo, Powf};
use super::lanes::{Cos, Exp, Exp2, Function, Ln, Log2, Log10, Sin};
use crate::simd::{LaneCount, Lanes, Simd, SupportedLaneCount};

ghost {
  from Rattle.core.specs.Numbers.Elementary.Faithful.Vectors use AreBothMended, AreMended, test_bit
};

/// Results, and a bit for each lane whose argument was out of range.
#[derive(Clone, Copy)]
struct Attempt<V> {
    values: V,
    missed: u64,
}

#[inline(always)]
fn settled<F: Function<T>, T: Lanes<N>, const N: usize>(
    x: Simd<T, N>,
    attempt: Attempt<Simd<T, N>>,
) -> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreMended N F-Function.gives x attempt.values attempt.missed result }
{
    if attempt.missed == 0 {
        return attempt.values;
    }
    mended::<F, T, N>(x, attempt.values, attempt.missed)
}

/// It stays a call, since it would take the registers of a loop.
#[inline(never)]
fn mended<F: Function<T>, T: Lanes<N>, const N: usize>(
    x: Simd<T, N>,
    values: Simd<T, N>,
    missed: u64,
) -> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreMended N F-Function.gives x values missed result }
{
    let (arguments, mut y) = (x.to_array(), values.to_array());
    let mut i = next_one(missed, 0);
    while i < N {
        y[i] = F::of_one(arguments[i]);
        i = next_one(missed, i + 1);
    }
    Simd::from_array(y)
}

#[inline(always)]
fn both_settled<F: OfTwo<T>, T: Lanes<N>, const N: usize>(
    x: Simd<T, N>,
    y: Simd<T, N>,
    attempt: Attempt<Simd<T, N>>,
) -> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreBothMended N F-OfTwo.gives x y attempt.values attempt.missed result }
{
    if attempt.missed == 0 {
        return attempt.values;
    }
    both_mended::<F, T, N>(x, y, attempt.values, attempt.missed)
}

#[inline(never)]
fn both_mended<F: OfTwo<T>, T: Lanes<N>, const N: usize>(
    x: Simd<T, N>,
    y: Simd<T, N>,
    values: Simd<T, N>,
    missed: u64,
) -> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreBothMended N F-OfTwo.gives x y values missed result }
{
    let (firsts, seconds, mut z) = (x.to_array(), y.to_array(), values.to_array());
    let mut i = next_one(missed, 0);
    while i < N {
        z[i] = F::of_one(firsts[i], seconds[i]);
        i = next_one(missed, i + 1);
    }
    Simd::from_array(z)
}

/// The first bit that is set from `start` on, or else `usize::MAX`.
#[inline]
fn next_one(bits: u64, start: usize) -> usize
    ensures later { start ≤ result }
    ensures skipped { (i : ℕ) → start ≤ i → i < result → test_bit bits i ≡ false }
    ensures found { result + 1 < 2 ^ usize_bits → test_bit bits result ≡ true }
{
    if start >= 64 || bits >> start == 0 {
        return usize::MAX;
    }
    start + (bits >> start).trailing_zeros() as usize
}

macro_rules! methods {
    ($T:ident, $format:path) => {
        methods! {
            $T, $format;
            exp_faithful: exp::exp, Exp, specs::Numbers::Elementary::exp, specs::Numbers::Elementary::Faithful::Model::exp;
            exp2_faithful: exp::exp2, Exp2, specs::Numbers::Elementary::exp2, specs::Numbers::Elementary::Faithful::Model::exp2;
            ln_faithful: log::ln, Ln, specs::Numbers::Elementary::ln, specs::Numbers::Elementary::Faithful::Model::ln;
            log2_faithful: log::log2, Log2, specs::Numbers::Elementary::log2, specs::Numbers::Elementary::Faithful::Model::log2;
            log10_faithful: log::log10, Log10, specs::Numbers::Elementary::log10, specs::Numbers::Elementary::Faithful::Model::log10;
            sin_faithful: trig::sin, Sin, specs::Numbers::Elementary::sin, specs::Numbers::Elementary::Faithful::Model::sin;
            cos_faithful: trig::cos, Cos, specs::Numbers::Elementary::cos, specs::Numbers::Elementary::Faithful::Model::cos;
        }
    };
    ($T:ident, $format:path; $($name:ident: $family:ident::$attempt:ident, $Function:ident, $outcome:path, $model:path;)*) => {
        impl<const N: usize> Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {$(
            /// In each lane, one of the two floats around the value, or the value itself if that is a float.
            ///
            /// A lane takes about ten times as long if its argument isn't finite, its exponential is near either end
            /// of the range or past it, its logarithm's argument isn't normal and above 0, or its angle is past
            /// 32768 in an `f32` or 10^9 in an `f64`. With many such lanes, the method without the suffix can be faster.
            ///
            /// A tiny argument can make a product subnormal, and some processors then take up to 100 times as long.
            /// That takes a size below 10^-12 in an `f32`, or 10^-100 in an `f64`.
            #[inline(always)]
            pub fn $name(self) -> Self
                ensures near { specs.faithful.AllFaithful $format $outcome self result }
                ensures same { specs.faithful.AllComputed ( $model $format ) self result }
                panics_only_if { 64 < N }
            {
                settled::<$Function, $T, N>(self, $family::$attempt(self))
            }
        )*

            /// In each lane, one of the two floats around the value. No lane is out of range.
            #[inline(always)]
            pub fn tanh_faithful(self) -> Self
                ensures near { specs.faithful.AllFaithful $format specs.elementary.tanh self result }
                ensures same { specs.faithful.AllComputed (specs.faithful_model.tanh $format ) self result }
                panics_only_if { 64 < N }
            {
                tanh::tanh(self)
            }

            /// In each lane, one of the two floats around the power, or the power itself if that is a float.
            ///
            /// A lane takes several times as long unless its base is normal and above 0, and its power is from about
            /// 10^-37 to 10^37.
            #[inline(always)]
            pub fn powf_faithful(self, exponent: Self) -> Self
                ensures near { specs.faithful.BothFaithful $format specs.elementary.powf self exponent result }
                ensures same { specs.faithful.BothComputed (specs.faithful_model.powf $format ) self exponent result }
                panics_only_if { 64 < N }
            {
                both_settled::<Powf, $T, N>(self, exponent, power::powf(self, exponent))
            }
        }
    };
}

methods!(f32, specs::Numbers::Elementary::Lanes::binary32);
methods!(f64, specs::Numbers::Elementary::Lanes::binary64);
