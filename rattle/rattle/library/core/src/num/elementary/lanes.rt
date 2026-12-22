// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The elementary functions of vectors. Each lane gets what the function of one float gives, but for a NaN's bits.
//!
//! Four lanes of `f64` take that function's main path together, and a lane that needs another goes alone. Four or eight
//! of `f32` make a guess, unless too few are in its range, and a lane that isn't sure of it goes alone. That code is
//! always inlined, since a call would lose all that it gains.

mod edges;
pub(crate) mod estimates;
mod exp;
mod floats;
mod four;
mod log;
mod pairs;
mod trig;
pub(crate) mod two;
mod usual;
mod waves;
mod wide;

use crate::simd::mask::every_lane;
use crate::simd::shuffles::recount;
use crate::simd::{LaneCount, Select, Simd, SupportedLaneCount};
use floats::{Flags, Floats};
use four::Reals;
use pairs::Guess;

ghost { from Rattle.core.specs.Numbers.Elementary.Lanes use InEach, InLanes };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use Passes };
ghost {
  from Rattle.core.specs.Numbers.Elementary.Models.Pairs use
    AreOnly, AreRight, AreRightAt, Test, Where, test_bit
};
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Wide use IsFew };

pub(crate) trait Function<T> {
    ghost gives: { T → T → Type 0 };

    fn of_one(x: T) -> T
        ensures { gives x result };
}

pub(crate) trait InFours: Function<f64> {
    ghost is_in_range: { Test };

    /// A bit for each lane that the main path may serve.
    fn in_range(x: Reals) -> u64
        ensures { Passes is_in_range x.lanes result };

    /// That path's results, and a bit for each lane that it serves if it is in range.
    fn of_four(x: Reals) -> (Reals, u64)
        ensures { AreRightAt 4 (Where is_in_range Self-Function.gives) x.lanes result.0.lanes result.1 };
}

pub(crate) trait Guessed: Function<f32> {
    ghost is_usual: { Test };

    /// With fewer usual lanes than this, a guess saves no time.
    const FEWEST: u32;

    fn usual<const N: usize>(x: Floats<N>) -> Flags<N>
    where
        LaneCount<N>: SupportedLaneCount,
        ensures { AreOnly N is_usual x.lanes result.lanes };

    fn guess<const N: usize>(x: Floats<N>) -> Guess<N>
    where
        LaneCount<N>: SupportedLaneCount,
        requires { IsFew N }
        ensures { AreRight N (Where is_usual Self-Function.gives) x.lanes result.values.lanes result.sure.lanes };

    /// A second guess, for lanes that the first leaves out.
    fn edges<const N: usize>(x: Floats<N>) -> Guess<N>
    where
        LaneCount<N>: SupportedLaneCount,
        ensures { AreRight N Self-Function.gives x.lanes result.values.lanes result.sure.lanes };
}

#[inline(always)]
pub(crate) fn of_narrow<F: Guessed, const N: usize>(x: Simd<f32, N>) -> Simd<f32, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { InEach F-Function.gives x result }
{
    if N == 4 || N == 8 {
        return at_once::<F, N>(x);
    }
    if N % 8 != 0 {
        return Simd::from_array(one_by_one::<F, f32, N>(x.to_array()));
    }

    let mut lanes = x.to_array();
    if N <= 16 {
        in_eights::<F, N>(&mut lanes);
    } else {
        many_eights::<F, N>(&mut lanes);
    }
    Simd::from_array(lanes)
}

#[inline(always)]
pub(crate) fn of_wide<F: InFours, const N: usize>(x: Simd<f64, N>) -> Simd<f64, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { InEach F-Function.gives x result }
{
    if N == 4 {
        return recount(four_at_once::<F>(recount(x)));
    }
    if N % 4 != 0 {
        return Simd::from_array(one_by_one::<F, f64, N>(x.to_array()));
    }

    let mut lanes = x.to_array();
    if N <= 8 {
        in_fours::<F, N>(&mut lanes);
    } else {
        many_fours::<F, N>(&mut lanes);
    }
    Simd::from_array(lanes)
}

#[inline(always)]
fn one_by_one<F: Function<T>, T: Copy, const N: usize>(x: [T; N]) -> [T; N]
    ensures { (or : T) (i : ℕ) → i < N → F-Function.gives (specs.simd.get_or x i or) (specs.simd.get_or result i or) }
{
    let (mut y, mut i) = (x, 0);
    while i < N {
        y[i] = F::of_one(x[i]);
        i += 1;
    }
    y
}

/// A dev build keeps this and `many_eights` as calls. A caller that computes on so many lanes gets far slower code
/// there, as would all that is inlined in it.
fn many_fours<F: InFours, const N: usize>(x: &mut [f64; N])
    requires { N % 4 ≡ 0 }
    ensures { InLanes N F-Function.gives x.old x.new }
{
    in_fours::<F, N>(x);
}

#[inline(always)]
fn in_fours<F: InFours, const N: usize>(x: &mut [f64; N])
    requires { N % 4 ≡ 0 }
    ensures { InLanes N F-Function.gives x.old x.new }
{
    let mut i = 0;
    while i < N {
        let rest = x.as_mut_slice().split_at_mut(i).1;
        let lanes = Simd::from_slice(rest);
        four_at_once::<F>(lanes).copy_to_slice(rest);
        i += 4;
    }
}

#[inline(always)]
fn four_at_once<F: InFours>(x: Simd<f64, 4>) -> Simd<f64, 4>
    ensures { InLanes 4 F-Function.gives x result }
{
    let inside = F::in_range(Reals { lanes: x });
    if inside == 0 {
        return Simd::from_array(apart::<F>(&x.to_array()));
    }

    let (values, sure) = F::of_four(Reals { lanes: x });
    let bits = sure & inside;
    if bits == 0b1111 {
        return values.lanes;
    }
    completed::<F>(&x.to_array(), &values.lanes.to_array(), bits)
}

/// This and `completed` stay calls, as `unguessed` does.
#[inline(never)]
fn apart<F: InFours>(x: &[f64; 4]) -> [f64; 4]
    ensures { InLanes 4 F-Function.gives x.now result }
{
    one_by_one::<F, f64, 4>(*x)
}

#[inline(never)]
fn completed<F: InFours>(x: &[f64; 4], values: &[f64; 4], sure: u64) -> Simd<f64, 4>
    requires { AreRightAt 4 F-Function.gives x.now values.now sure }
    ensures { InLanes 4 F-Function.gives x.now result }
{
    if sure == 0 {
        return Simd::from_array(one_by_one::<F, f64, 4>(*x));
    }
    Simd::from_array(filled_in::<F, f64, 4>(x, *values, sure))
}

fn many_eights<F: Guessed, const N: usize>(x: &mut [f32; N])
    requires { N % 8 ≡ 0 }
    ensures { InLanes N F-Function.gives x.old x.new }
{
    in_eights::<F, N>(x);
}

#[inline(always)]
fn in_eights<F: Guessed, const N: usize>(x: &mut [f32; N])
    requires { N % 8 ≡ 0 }
    ensures { InLanes N F-Function.gives x.old x.new }
{
    let mut i = 0;
    while i < N {
        let rest = x.as_mut_slice().split_at_mut(i).1;
        let lanes = Simd::from_slice(rest);
        at_once::<F, 8>(lanes).copy_to_slice(rest);
        i += 8;
    }
}

#[inline(always)]
fn at_once<F: Guessed, const N: usize>(x: Simd<f32, N>) -> Simd<f32, N>
where
    LaneCount<N>: SupportedLaneCount,
    requires { IsFew N }
    ensures { InLanes N F-Function.gives x result }
{
    let usual = F::usual(Floats { lanes: x }).lanes.to_bitmask();
    if usual.count_ones() < F::FEWEST {
        return unguessed::<F, N>(&x.to_array());
    }

    let Guess { values, sure } = F::guess(Floats { lanes: x });
    let bits = sure.lanes.to_bitmask() & usual;
    if bits == every_lane::<N>() {
        return values.lanes;
    }
    mended::<F, N>(&x.to_array(), &values.lanes.to_array(), bits)
}

/// This and `mended` stay calls, since they would take the registers of a loop. They take references, since a vector
/// that may be passed by value is also kept as words.
#[inline(never)]
fn unguessed<F: Guessed, const N: usize>(x: &[f32; N]) -> Simd<f32, N>
where
    LaneCount<N>: SupportedLaneCount,
    requires { N ≤ 8 }
    ensures { InLanes N F-Function.gives x.now result }
{
    let lanes = Simd::from_array(*x);
    let Guess { values, sure } = F::edges(Floats { lanes });
    let bits = sure.lanes.to_bitmask();
    if bits == every_lane::<N>() {
        return values.lanes;
    }
    if bits == 0 {
        return Simd::from_array(one_by_one::<F, f32, N>(*x));
    }
    Simd::from_array(filled_in::<F, f32, N>(x, values.lanes.to_array(), bits))
}

#[inline(never)]
fn mended<F: Guessed, const N: usize>(x: &[f32; N], guess: &[f32; N], sure: u64) -> Simd<f32, N>
where
    LaneCount<N>: SupportedLaneCount,
    requires few { N ≤ 8 }
    requires right { AreRightAt N F-Function.gives x.now guess.now sure }
    ensures { InLanes N F-Function.gives x.now result }
{
    let (lanes, guess) = (Simd::from_array(*x), Simd::from_array(*guess));
    let edges = F::edges(Floats { lanes });
    let guess = edges.sure.lanes.select(edges.values.lanes, guess);
    let sure = sure | edges.sure.lanes.to_bitmask();
    Simd::from_array(filled_in::<F, f32, N>(x, guess.to_array(), sure))
}

/// It skips to each lane that isn't sure, since a test of every lane would often be mispredicted.
#[inline(always)]
fn filled_in<F: Function<T>, T: Copy, const N: usize>(
    x: &[T; N],
    guess: [T; N],
    sure: u64,
) -> [T; N]
    requires { N ≤ 8 }
    ensures {
        (or : T) (i : ℕ)
        → i < N
        → (test_bit sure i ≡ true → F-Function.gives (specs.simd.get_or x.now i or) (specs.simd.get_or guess i or))
        → F-Function.gives (specs.simd.get_or x.now i or) (specs.simd.get_or result i or)
    }
{
    let (mut y, mut i) = (guess, next_zero(sure, 0));
    while i < N {
        y[i] = F::of_one(x[i]);
        i = next_zero(sure, i + 1);
    }
    y
}

#[inline]
fn next_zero(bits: u64, start: usize) -> usize
    requires { start ≤ 8 }
    ensures later { start ≤ result }
    ensures skipped { (i : ℕ) → start ≤ i → i < result → i < 64 → test_bit bits i ≡ true }
{
    start + ((bits >> start).trailing_ones() as usize)
}

macro_rules! functions {
    ($($Name:ident: $name:ident, $guesses:ident, $kind:ident, $fewest:literal, $is_usual:path, $gives:path;)*) => {$(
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

        impl Guessed for $Name {
            ghost is_usual = { $is_usual };

            const FEWEST: u32 = $fewest;

            #[inline(always)]
            fn usual<const N: usize>(x: Floats<N>) -> Flags<N>
            where
                LaneCount<N>: SupportedLaneCount,
            {
                usual::$kind(x)
            }

            #[inline(always)]
            fn guess<const N: usize>(x: Floats<N>) -> Guess<N>
            where
                LaneCount<N>: SupportedLaneCount,
            {
                $guesses::$name(x)
            }

            #[inline(always)]
            fn edges<const N: usize>(x: Floats<N>) -> Guess<N>
            where
                LaneCount<N>: SupportedLaneCount,
            {
                edges::$kind(x)
            }
        }
    )*};
}

functions! {
    Exp: exp, pairs, exp, 1, specs::Numbers::Elementary::Models::Pairs::usual_exp, specs::Numbers::Elementary::Models::OneLane::exp;
    Exp2: exp2, pairs, exp2, 1, specs::Numbers::Elementary::Models::Pairs::usual_exp2, specs::Numbers::Elementary::Models::OneLane::exp2;
    Ln: ln, pairs, logarithm, 1, specs::Numbers::Elementary::Models::Pairs::usual_logarithm, specs::Numbers::Elementary::Models::OneLane::ln;
    Log2: log2, pairs, logarithm, 1, specs::Numbers::Elementary::Models::Pairs::usual_logarithm, specs::Numbers::Elementary::Models::OneLane::log2;
    Log10: log10, pairs, logarithm, 1, specs::Numbers::Elementary::Models::Pairs::usual_logarithm, specs::Numbers::Elementary::Models::OneLane::log10;
    Sin: sin, waves, wave, 2, specs::Numbers::Elementary::Models::Pairs::usual_wave, specs::Numbers::Elementary::Models::OneLane::sin;
    Cos: cos, waves, wave, 2, specs::Numbers::Elementary::Models::Pairs::usual_wave, specs::Numbers::Elementary::Models::OneLane::cos;
}

macro_rules! main_paths {
    ($($Name:ident: $family:ident::$name:ident, $range:ident, $is_in_range:path;)*) => {$(
        impl InFours for $Name {
            ghost is_in_range = { $is_in_range };

            #[inline(always)]
            fn in_range(x: Reals) -> u64 {
                $family::$range(x)
            }

            #[inline(always)]
            fn of_four(x: Reals) -> (Reals, u64) {
                $family::$name(x)
            }
        }
    )*};
}

main_paths! {
    Exp: exp::exp, exp_range, specs::Numbers::Elementary::Models::Four::exp_range;
    Exp2: exp::exp2, exp2_range, specs::Numbers::Elementary::Models::Four::exp2_range;
    Ln: log::ln, normal_range, specs::Numbers::Elementary::Models::Four::normal_range;
    Log2: log::log2, normal_range, specs::Numbers::Elementary::Models::Four::normal_range;
    Log10: log::log10, normal_range, specs::Numbers::Elementary::Models::Four::normal_range;
    Sin: trig::sin, any_angle, specs::Numbers::Elementary::Models::Four::any_angle;
    Cos: trig::cos, any_angle, specs::Numbers::Elementary::Models::Four::any_angle;
}
