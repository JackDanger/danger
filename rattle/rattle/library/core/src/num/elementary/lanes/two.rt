// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions of two vectors. Those of `f32` go as in `estimates`, and those of `f64` go one lane at a time.

use super::estimates::{angles, between, log, signed};
use super::floats::Floats;
use super::four::{Reals, Words};
use super::next_zero;
use super::pairs::Guess;
use super::wide::{narrowed_if_moderate, spread};
use crate::simd::mask::every_lane;
use crate::simd::{LaneCount, Simd, SupportedLaneCount};

ghost { from Rattle.core.specs.Numbers.Elementary.Lanes use InBoth, InEachOfBoth };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use Each, lane, real, word };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Pairs use test_bit };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Wide use IsFew };

pub(crate) trait OfTwo<T> {
    ghost gives: { T → T → T → Type 0 };

    fn of_one(x: T, y: T) -> T
        ensures { gives x y result };
}

pub(crate) trait EstimatedOfTwo: OfTwo<f32> {
    /// The least first argument.
    const LOW: f32;

    fn estimate(x: Reals, y: Reals) -> Reals
        ensures {
            Each λ i.
                specs.lane_model.ServesTwo LOW Self-OfTwo.gives (real x.lanes i) (real y.lanes i) (real result.lanes i)
        };
}

#[inline(always)]
fn one_by_one<F: OfTwo<T>, T: Copy, const N: usize>(x: [T; N], y: [T; N]) -> [T; N]
    ensures {
        (or : T) (i : ℕ)
        → i < N
        → F-OfTwo.gives (specs.simd.get_or x i or) (specs.simd.get_or y i or) (specs.simd.get_or result i or)
    }
{
    let (mut z, mut i) = (x, 0);
    while i < N {
        z[i] = F::of_one(x[i], y[i]);
        i += 1;
    }
    z
}

#[inline(always)]
pub(crate) fn of_narrow<F: EstimatedOfTwo, const N: usize>(
    x: Simd<f32, N>,
    y: Simd<f32, N>,
) -> Simd<f32, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { InEachOfBoth F-OfTwo.gives x y result }
{
    if N == 4 || N == 8 {
        return at_once::<F, N>(x, y);
    }
    if N <= 16 {
        return Simd::from_array(in_eights::<F, N>(x.to_array(), y.to_array()));
    }
    Simd::from_array(many_eights::<F, N>(x.to_array(), y.to_array()))
}

#[inline(always)]
pub(crate) fn of_wide<F: OfTwo<f64>, const N: usize>(
    x: Simd<f64, N>,
    y: Simd<f64, N>,
) -> Simd<f64, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { InEachOfBoth F-OfTwo.gives x y result }
{
    Simd::from_array(one_by_one::<F, f64, N>(x.to_array(), y.to_array()))
}

/// A dev build keeps this as a call, as it does that for one vector.
fn many_eights<F: EstimatedOfTwo, const N: usize>(x: [f32; N], y: [f32; N]) -> [f32; N]
    ensures { InBoth N F-OfTwo.gives x y result }
{
    in_eights::<F, N>(x, y)
}

#[inline(always)]
fn in_eights<F: EstimatedOfTwo, const N: usize>(x: [f32; N], y: [f32; N]) -> [f32; N]
    ensures { InBoth N F-OfTwo.gives x y result }
{
    if N % 8 != 0 {
        return one_by_one::<F, f32, N>(x, y);
    }

    let (mut z, mut i) = (x, 0);
    while i < N {
        let first = Simd::from_slice(x.as_slice().split_at(i).1);
        let second = Simd::from_slice(y.as_slice().split_at(i).1);
        at_once::<F, 8>(first, second).copy_to_slice(z.as_mut_slice().split_at_mut(i).1);
        i += 8;
    }
    z
}

#[inline(always)]
fn at_once<F: EstimatedOfTwo, const N: usize>(x: Simd<f32, N>, y: Simd<f32, N>) -> Simd<f32, N>
where
    LaneCount<N>: SupportedLaneCount,
    requires { IsFew N }
    ensures { InBoth N F-OfTwo.gives x y result }
{
    let (a, b) = (Floats { lanes: x }, Floats { lanes: y });
    let usual = between(a, false, F::LOW, 1e38) & between(b, false, -1e38, 1e38);
    if !usual.lanes.any() {
        return Simd::from_array(apart::<F, N>(&x.to_array(), &y.to_array()));
    }

    let Guess { values, sure } = guess::<F, N>(a, b);
    let sure = (sure & usual).lanes.to_bitmask();
    if sure == every_lane::<N>() {
        return values.lanes;
    }
    Simd::from_array(filled_in::<F, N>(
        &x.to_array(),
        &y.to_array(),
        &values.lanes.to_array(),
        sure,
    ))
}

#[inline(always)]
fn guess<F: EstimatedOfTwo, const N: usize>(x: Floats<N>, y: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    requires { IsFew N }
    ensures {
        specs.lane_model.AreRightOfTwo N F-EstimatedOfTwo.LOW F-OfTwo.gives x.lanes y.lanes result.values.lanes
            result.sure.lanes
    }
{
    let (x, y) = (spread(x.to_bits()), spread(y.to_bits()));
    let (bits, sure) = narrowed_if_moderate::<N>(on_bits::<F>(x.0, y.0), on_bits::<F>(x.1, y.1));
    Guess {
        values: Floats::from_bits(bits),
        sure,
    }
}

#[inline(always)]
fn on_bits<F: EstimatedOfTwo>(x: Words, y: Words) -> Words
    ensures {
        Each λ i.
            specs.lane_model.OnBitsOfTwo F-EstimatedOfTwo.LOW F-OfTwo.gives (word x.lanes i) (word y.lanes i)
                (word result.lanes i)
    }
{
    F::estimate(signed(x), signed(y)).to_bits()
}

/// This and `filled_in` stay calls, as those for one vector do.
#[inline(never)]
fn apart<F: OfTwo<f32>, const N: usize>(x: &[f32; N], y: &[f32; N]) -> [f32; N]
    ensures { InBoth N F-OfTwo.gives x.now y.now result }
{
    one_by_one::<F, f32, N>(*x, *y)
}

#[inline(never)]
fn filled_in<F: OfTwo<f32>, const N: usize>(
    x: &[f32; N],
    y: &[f32; N],
    guess: &[f32; N],
    sure: u64,
) -> [f32; N]
    requires few { N ≤ 8 }
    requires right {
        (i : ℕ) → i < N → test_bit sure i ≡ true → F-OfTwo.gives (lane x.now i) (lane y.now i) (lane guess.now i)
    }
    ensures { InBoth N F-OfTwo.gives x.now y.now result }
{
    let (mut z, mut i) = (*guess, next_zero(sure, 0));
    while i < N {
        z[i] = F::of_one(x[i], y[i]);
        i = next_zero(sure, i + 1);
    }
    z
}

macro_rules! functions {
    ($($Name:ident: $family:ident::$name:ident, $low:literal, $gives:path;)*) => {$(
        pub(crate) struct $Name;

        impl OfTwo<f32> for $Name {
            ghost gives = { $gives specs.lanes.binary32 };

            #[inline]
            fn of_one(x: f32, y: f32) -> f32 {
                x.$name(y)
            }
        }

        impl OfTwo<f64> for $Name {
            ghost gives = { $gives specs.lanes.binary64 };

            #[inline]
            fn of_one(x: f64, y: f64) -> f64 {
                x.$name(y)
            }
        }

        impl EstimatedOfTwo for $Name {
            const LOW: f32 = $low;

            #[inline(always)]
            fn estimate(x: Reals, y: Reals) -> Reals {
                $family::$name(x, y)
            }
        }
    )*};
}

functions! {
    Powf: log::powf, 1e-29, specs::Numbers::Elementary::Models::OneLane::powf;
    Hypot: angles::hypot, -1e38, specs::Numbers::Elementary::Models::OneLane::hypot;
    Atan2: angles::atan2, -1e38, specs::Numbers::Elementary::Models::OneLane::atan2;
}
