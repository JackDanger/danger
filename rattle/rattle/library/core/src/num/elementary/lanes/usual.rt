// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lanes of `f32` for which a guess from `pairs` or `waves` counts.

use super::floats::{Flags, Floats, bits, floats};
use crate::simd::{LaneCount, SupportedLaneCount};

ghost { from Rattle.core.specs.Numbers.Elementary.Models.Pairs use AreOnly };

/// The power has to be a normal number.
#[inline(always)]
pub(super) fn exp<const N: usize>(x: Floats<N>) -> Flags<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreOnly N specs.pairs_model.usual_exp x.lanes result.lanes }
{
    x.abs().is_at_most(floats(85.5))
}

#[inline(always)]
pub(super) fn exp2<const N: usize>(x: Floats<N>) -> Flags<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreOnly N specs.pairs_model.usual_exp2 x.lanes result.lanes }
{
    x.abs().is_at_most(floats(123.0))
}

/// The normal numbers above 0.
#[inline(always)]
pub(super) fn logarithm<const N: usize>(x: Floats<N>) -> Flags<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreOnly N specs.pairs_model.usual_logarithm x.lanes result.lanes }
{
    (x.to_bits() + bits(0xff80_0000)).is_below(bits(0x7f00_0000))
}

/// A larger angle needs more of pi.
#[inline(always)]
pub(super) fn wave<const N: usize>(x: Floats<N>) -> Flags<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { AreOnly N specs.pairs_model.usual_wave x.lanes result.lanes }
{
    x.abs().is_at_most(floats(5e10))
}
