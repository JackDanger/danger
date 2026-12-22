// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors whose lanes have 32 bits. Their contracts are about each lane alone, so a caller's proof is that of scalar code.

use crate::ops::{Add, BitAnd, BitOr, Div, Mul, Not, Shl, Shr, Sub};
use crate::simd::casts::{bits_to_floats, floats_to_bits};
use crate::simd::cmp::{SimdPartialEq, SimdPartialOrd};
use crate::simd::{LaneCount, Mask, Select, Simd, StdFloat, SupportedLaneCount};

ghost {
  from Rattle.core.specs.Numbers.Elementary.Models.Floats use Each, abs, flag, from_bits, mul_add
};
ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use lane, real, word };

#[derive(Clone, Copy)]
pub(crate) struct Floats<const N: usize>
where
    LaneCount<N>: SupportedLaneCount,
{
    pub(super) lanes: Simd<f32, N>,
}

#[derive(Clone, Copy)]
pub(super) struct Bits<const N: usize>
where
    LaneCount<N>: SupportedLaneCount,
{
    pub(super) lanes: Simd<u32, N>,
}

#[derive(Clone, Copy)]
pub(crate) struct Flags<const N: usize>
where
    LaneCount<N>: SupportedLaneCount,
{
    pub(super) lanes: Mask<i32, N>,
}

#[inline]
pub(super) fn floats<const N: usize>(value: f32) -> Floats<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { Each N λ i. real result.lanes i ≡ specs.f64.forget_nan_bits value }
{
    Floats {
        lanes: Simd::splat(value),
    }
}

#[inline]
pub(super) fn bits<const N: usize>(value: u32) -> Bits<N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { Each N λ i. word result.lanes i ≡ value }
{
    Bits {
        lanes: Simd::splat(value),
    }
}

impl<const N: usize> Floats<N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline]
    pub(super) fn from_bits(bits: Bits<N>) -> Floats<N>
        ensures { Each N λ i. real result.lanes i ≡ from_bits (word bits.lanes i) }
    {
        Floats {
            lanes: bits_to_floats(bits.lanes),
        }
    }

    #[inline]
    pub(super) fn to_bits(self) -> Bits<N>
        ensures { Each N λ i. word result.lanes i ≡ specs.bits.of_f32 (lane self.lanes i) }
    {
        Bits {
            lanes: floats_to_bits(self.lanes),
        }
    }

    #[inline]
    pub(super) fn abs(self) -> Floats<N>
        ensures { Each N λ i. real result.lanes i ≡ abs (real self.lanes i) }
    {
        Floats::from_bits(self.to_bits() & bits(0x7fff_ffff))
    }

    #[inline]
    pub(super) fn mul_add(self, factor: Floats<N>, term: Floats<N>) -> Floats<N>
        ensures {
            Each N λ i. real result.lanes i ≡ mul_add (real self.lanes i) (real factor.lanes i) (real term.lanes i)
        }
    {
        Floats {
            lanes: self.lanes.mul_add(factor.lanes, term.lanes),
        }
    }

    #[inline]
    pub(super) fn equals(self, other: Floats<N>) -> Flags<N>
        ensures { Each N λ i. flag result.lanes i ≡ specs.simd.f32.eq (real self.lanes i) (real other.lanes i) }
    {
        Flags {
            lanes: self.lanes.simd_eq(other.lanes),
        }
    }

    #[inline]
    pub(super) fn is_at_most(self, other: Floats<N>) -> Flags<N>
        ensures { Each N λ i. flag result.lanes i ≡ specs.simd.f32.le (real self.lanes i) (real other.lanes i) }
    {
        Flags {
            lanes: self.lanes.simd_le(other.lanes),
        }
    }
}

impl<const N: usize> Bits<N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline]
    pub(super) fn is_below(self, other: Bits<N>) -> Flags<N>
        ensures { Each N λ i. flag result.lanes i ≡ specs.simd.u32.lt (word self.lanes i) (word other.lanes i) }
    {
        Flags {
            lanes: self.lanes.simd_lt(other.lanes),
        }
    }
}

impl<const N: usize> Flags<N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline]
    pub(super) fn select(self, yes: Floats<N>, no: Floats<N>) -> Floats<N>
        ensures { Each N λ i. real result.lanes i ≡ cond (flag self.lanes i) (real yes.lanes i) (real no.lanes i) }
    {
        Floats {
            lanes: self.lanes.select(yes.lanes, no.lanes),
        }
    }
}

impl<const N: usize> Not for Flags<N>
where
    LaneCount<N>: SupportedLaneCount,
{
    type Output = Self;

    ghost gives = { λ a result. Each N λ i. flag result.lanes i ≡ true → not (flag a.lanes i) ≡ true };

    #[inline]
    fn not(self) -> Self {
        Flags { lanes: !self.lanes }
    }
}

macro_rules! operators {
    ($($Trait:ident $name:ident for $T:ident: $gives:path;)*) => {$(
        impl<const N: usize> $Trait for $T<N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. $gives N a.lanes b.lanes result.lanes };

            #[inline]
            fn $name(self, other: Self) -> Self {
                $T { lanes: self.lanes.$name(other.lanes) }
            }
        }
    )*};
}

operators! {
    Add add for Floats: specs::Numbers::Elementary::Models::Floats::AreSums;
    Sub sub for Floats: specs::Numbers::Elementary::Models::Floats::AreDifferences;
    Mul mul for Floats: specs::Numbers::Elementary::Models::Floats::AreProducts;
    Div div for Floats: specs::Numbers::Elementary::Models::Floats::AreQuotients;
    Add add for Bits: specs::Numbers::Elementary::Models::Floats::AreWrappedSums;
    BitAnd bitand for Bits: specs::Numbers::Elementary::Models::Floats::AreMasked;
    Shl shl for Bits: specs::Numbers::Elementary::Models::Floats::AreShiftedLeft;
    Shr shr for Bits: specs::Numbers::Elementary::Models::Floats::AreShiftedRight;
    BitAnd bitand for Flags: specs::Numbers::Elementary::Models::Floats::AreBoth;
    BitOr bitor for Flags: specs::Numbers::Elementary::Models::Floats::AreEither;
}
