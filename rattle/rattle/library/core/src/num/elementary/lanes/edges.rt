// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lanes of `f32` whose results need no arithmetic, since they are 0, infinite or NaN.

use super::floats::{Floats, floats};
use super::pairs::Guess;
use crate::simd::{LaneCount, SupportedLaneCount};

ghost { from Rattle.core.specs.Numbers.Elementary.Models.Floats use Each, flag };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use real };
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Pairs use AreRight };

#[inline(always)]
pub(super) fn exp<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreRight N (specs.one_lane.exp specs.lanes.binary32) x.lanes result.values.lanes result.sure.lanes }
{
    saturated(x, -106.0, 90.0)
}

#[inline(always)]
pub(super) fn exp2<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreRight N (specs.one_lane.exp2 specs.lanes.binary32) x.lanes result.values.lanes result.sure.lanes }
{
    saturated(x, -152.0, 130.0)
}

#[inline(always)]
fn saturated<const N: usize>(x: Floats<N>, least: f32, most: f32) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures {
        Each N λ i.
            let guess = specs.pairs_model.saturated (real x.lanes i) least most in
            (real result.values.lanes i ≡ guess.0) × (flag result.sure.lanes i ≡ true → guess.1 ≡ true)
    }
{
    // The sum keeps a NaN.
    let vanishes = x.is_at_most(floats(least));
    Guess {
        values: vanishes.select(floats(0.0), x + floats(f32::INFINITY)),
        sure: vanishes | !x.is_at_most(floats(most)),
    }
}

#[inline(always)]
pub(super) fn logarithm<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures ln { AreRight N (specs.one_lane.ln specs.lanes.binary32) x.lanes result.values.lanes result.sure.lanes }
    ensures log2 { AreRight N (specs.one_lane.log2 specs.lanes.binary32) x.lanes result.values.lanes result.sure.lanes }
    ensures log10 { AreRight N (specs.one_lane.log10 specs.lanes.binary32) x.lanes result.values.lanes result.sure.lanes }
{
    let (is_zero, is_infinite) = (x.equals(floats(0.0)), x.equals(floats(f32::INFINITY)));
    let others = is_zero.select(floats(f32::NEG_INFINITY), floats(f32::NAN));
    Guess {
        values: is_infinite.select(x, others),
        sure: is_infinite | is_zero | !floats(0.0).is_at_most(x),
    }
}

#[inline(always)]
pub(super) fn wave<const N: usize>(x: Floats<N>) -> Guess<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures sin { AreRight N (specs.one_lane.sin specs.lanes.binary32) x.lanes result.values.lanes result.sure.lanes }
    ensures cos { AreRight N (specs.one_lane.cos specs.lanes.binary32) x.lanes result.values.lanes result.sure.lanes }
{
    Guess {
        values: floats(f32::NAN),
        sure: x.abs().equals(floats(f32::INFINITY)) | !x.equals(x),
    }
}
