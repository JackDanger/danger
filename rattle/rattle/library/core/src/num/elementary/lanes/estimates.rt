// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions whose guess for a vector of `f32`s comes from an estimate in `f64`, as in `narrow`.

pub(super) mod angles;
mod exp;
pub(super) mod log;

use super::floats::{Flags, Floats, bits, floats};
use super::four::{Reals, Words, words};
use super::pairs::Guess;
use super::wide::{SIGN, narrowed_if_moderate, spread, widened};
use super::{Function, Guessed, one_by_one};
use crate::simd::{LaneCount, Simd, SupportedLaneCount};

ghost { from Rattle.core.specs.Numbers.Elementary.Estimates use Serves, is_between };
ghost { from Rattle.core.specs.Numbers.Elementary.Lanes use InEach };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use Each, real, word };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Pairs use AreOnly, AreRight, Where };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Wide use IsFew };

pub(crate) trait Estimated: Function<f32> {
    /// An odd function is estimated at its argument's size.
    const IS_ODD: bool;

    /// The range in which `estimate` counts.
    const LOW: f32;
    const HIGH: f32;

    fn estimate(x: Reals) -> Reals
        ensures { Each λ i. Serves IS_ODD LOW HIGH Self-Function.gives (real x.lanes i) (real result.lanes i) };
}

#[inline(always)]
pub(crate) fn of_wide<F: Function<f64>, const N: usize>(x: Simd<f64, N>) -> Simd<f64, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { InEach F-Function.gives x result }
{
    Simd::from_array(one_by_one::<F, f64, N>(x.to_array()))
}

impl<F: Estimated> Guessed for F {
    ghost is_usual = { is_between F-Estimated.IS_ODD F-Estimated.LOW F-Estimated.HIGH };

    const FEWEST: u32 = 2;

    #[inline(always)]
    fn usual<const N: usize>(x: Floats<N>) -> Flags<N>
    where
        LaneCount<N>: SupportedLaneCount,
    {
        between(x, F::IS_ODD, F::LOW, F::HIGH)
    }

    #[inline(always)]
    fn guess<const N: usize>(x: Floats<N>) -> Guess<N>
    where
        LaneCount<N>: SupportedLaneCount,
    {
        // Adding the sign bit flips it.
        let x = x.to_bits();
        let sign = if F::IS_ODD { x & bits(SIGN) } else { bits(0) };
        let (first, second) = spread(x + sign);
        let (values, sure) = narrowed_if_moderate::<N>(on_bits::<F>(first), on_bits::<F>(second));
        Guess {
            values: Floats::from_bits(values + sign),
            sure,
        }
    }

    /// The lanes that are 0 share one call.
    #[inline(always)]
    fn edges<const N: usize>(x: Floats<N>) -> Guess<N>
    where
        LaneCount<N>: SupportedLaneCount,
    {
        Guess {
            values: Floats {
                lanes: Simd::splat(F::of_one(0.0)),
            },
            sure: x.to_bits().is_below(bits(1)),
        }
    }
}

/// It leaves out what is near 0, where `widened` and some estimates fail.
#[inline(always)]
pub(super) fn between<const N: usize>(x: Floats<N>, by_size: bool, low: f32, high: f32) -> Flags<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreOnly N (is_between by_size low high) x.lanes result.lanes }
{
    let size = x.abs();
    let x = if by_size { size } else { x };
    floats(1e-29).is_at_most(size) & floats(low).is_at_most(x) & x.is_at_most(floats(high))
}

/// `widened`, for either sign.
#[inline(always)]
pub(super) fn signed(x: Words) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.lane_model.signed (word x.lanes i) }
{
    // This carries the sign three places up.
    widened((x + words(0x3_8000_0000)) & words(0x4_7fff_ffff))
}

#[inline(always)]
fn on_bits<F: Estimated>(x: Words) -> Words
    ensures {
        Each λ i.
            specs.lane_model.OnBits F-Estimated.IS_ODD F-Estimated.LOW F-Estimated.HIGH F-Function.gives
                (word x.lanes i) (word result.lanes i)
    }
{
    F::estimate(if F::IS_ODD { widened(x) } else { signed(x) }).to_bits()
}

macro_rules! estimated {
    ($($Name:ident: $family:ident::$name:ident, $is_odd:literal, $low:literal..=$high:literal, $gives:path;)*) => {$(
        pub(crate) struct $Name;

        impl Function<f32> for $Name {
            ghost gives = { $gives specs.lanes.binary32 };

            #[inline]
            fn of_one(x: f32) -> f32 {
                x.$name()
            }
        }

        impl Function<f64> for $Name {
            ghost gives = { $gives specs.lanes.binary64 };

            #[inline]
            fn of_one(x: f64) -> f64 {
                x.$name()
            }
        }

        impl Estimated for $Name {
            const IS_ODD: bool = $is_odd;
            const LOW: f32 = $low;
            const HIGH: f32 = $high;

            #[inline(always)]
            fn estimate(x: Reals) -> Reals {
                $family::$name(x)
            }
        }
    )*};
}

estimated! {
    ExpM1: exp::exp_m1, false, -200.0..=87.0, specs::Numbers::Elementary::Models::OneLane::exp_m1;
    Sinh: exp::sinh, true, 1e-29..=87.0, specs::Numbers::Elementary::Models::OneLane::sinh;
    Cosh: exp::cosh, false, -87.0..=87.0, specs::Numbers::Elementary::Models::OneLane::cosh;
    Tanh: exp::tanh, true, 1e-29..=100.0, specs::Numbers::Elementary::Models::OneLane::tanh;
    Ln1p: log::ln_1p, false, -0.99999994..=1e38, specs::Numbers::Elementary::Models::OneLane::ln_1p;
    Asinh: log::asinh, true, 1e-29..=1e38, specs::Numbers::Elementary::Models::OneLane::asinh;
    Acosh: log::acosh, false, 1.0000001..=1e38, specs::Numbers::Elementary::Models::OneLane::acosh;
    Atanh: log::atanh, true, 1e-29..=0.99999994, specs::Numbers::Elementary::Models::OneLane::atanh;
    Cbrt: log::cbrt, true, 1e-29..=1e38, specs::Numbers::Elementary::Models::OneLane::cbrt;
    Tan: angles::tan, true, 1e-29..=1.9e6, specs::Numbers::Elementary::Models::OneLane::tan;
    Asin: angles::asin, true, 1e-29..=0.99999994, specs::Numbers::Elementary::Models::OneLane::asin;
    Acos: angles::acos, false, -1.0..=1.0, specs::Numbers::Elementary::Models::OneLane::acos;
    Atan: angles::atan, true, 1e-29..=1e29, specs::Numbers::Elementary::Models::OneLane::atan;
}
