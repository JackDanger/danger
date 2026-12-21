// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the functions need of a vector. The contracts are about each lane alone, so a caller's proof is that of scalar code.

use crate::ops::{Add, Div, Mul, Sub};
use crate::simd::casts::{bits_to_floats, floats_to_bits, reals_to_words, words_to_reals};
use crate::simd::cmp::SimdPartialOrd;
use crate::simd::num::SimdFloat;
use crate::simd::{LaneCount, Select, Simd, StdFloat, SupportedLaneCount};

ghost { from Rattle.core.specs.Numbers.Elementary.Faithful.Vectors use AreOperators, View, view };

/// A constant at each width.
pub(super) type Constant = (f32, f64);

/// Adding this, 1.5 * 2^23 or 1.5 * 2^52, rounds to a whole number, which is then in the low bits. Such a sum is
/// called *shifted*.
pub(super) const WHOLE: Constant = (12582912.0, 6755399441055744.0);
pub(super) const BELOW_WHOLE: Constant = (WHOLE.0 - 1.0, WHOLE.1 - 1.0);

pub(super) trait Vector: Copy
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Div<Output = Self> {
    ghost it: { View Self };
    ghost laws: { AreOperators it Self-Add.gives Self-Sub.gives Self-Mul.gives Self-Div.gives };

    fn all(value: Constant) -> Self
        ensures { specs.vectors.AreAll it value result };

    fn mul_add(self, factor: Self, term: Self) -> Self
        ensures { specs.vectors.AreFused it self factor term result };

    /// `self` times two to a shifted number, where both it and the result are normal.
    fn scaled(self, shifted: Self) -> Self
        ensures { specs.vectors.OfFinite it specs.faithful_model.scaled self shifted result };

    /// `self`, negated where a shifted number is odd.
    fn flipped(self, shifted: Self) -> Self
        ensures { specs.vectors.OfFinite it specs.faithful_model.flipped self shifted result };

    fn size(self) -> Self
        ensures { specs.vectors.AreSizes it self result };

    /// The first where `self` is below the other, and else the second.
    fn if_below(self, other: Self, first: Self, second: Self) -> Self
        ensures { specs.vectors.AreChosen it self other first second result };

    /// The shifted number that scales `self` to between the roots of 1/8 and 1/2.
    fn doublings(self) -> Self
        ensures { specs.vectors.OfFinite it (λ f x _. specs.faithful_model.doublings f x) self self result };

    /// A bit for each lane that is a NaN, or above the limit in size.
    fn beyond(self, limit: Constant) -> u64
        ensures { specs.vectors.Misses it (specs.faithful_model.is_within it.format limit) self result };

    /// A bit for each lane that isn't a normal number above 0.
    fn abnormal(self) -> u64
        ensures { specs.vectors.Misses it (specs.faithful_model.is_normal it.format) self result };
}

macro_rules! vectors {
    ($($T:ident $Bits:ident, $field:tt, $fraction:literal, $root:literal, $to_bits:ident, $from_bits:ident, $format:path;)*) => {$(
        impl<const N: usize> Vector for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost it = { view $format N };

            #[inline(always)]
            fn all(value: Constant) -> Self {
                Simd::splat(value.$field)
            }

            #[inline(always)]
            fn mul_add(self, factor: Self, term: Self) -> Self {
                StdFloat::mul_add(self, factor, term)
            }

            #[inline(always)]
            fn scaled(self, shifted: Self) -> Self {
                $from_bits($to_bits(self) + ($to_bits(shifted) << Simd::splat($fraction)))
            }

            #[inline(always)]
            fn flipped(self, shifted: Self) -> Self {
                $from_bits($to_bits(self) + ($to_bits(shifted) << Simd::splat($Bits::BITS as $Bits - 1)))
            }

            #[inline(always)]
            fn size(self) -> Self {
                self.abs()
            }

            #[inline(always)]
            fn if_below(self, other: Self, first: Self, second: Self) -> Self {
                self.simd_lt(other).select(first, second)
            }

            #[inline(always)]
            fn doublings(self) -> Self {
                // The sign's bit keeps the difference above 0, and the shift makes it a bias.
                const SIGN: $Bits = 1 << ($Bits::BITS - 1);
                const START: $Bits = WHOLE.$field.to_bits() - (SIGN >> $fraction);
                let biased = (Simd::splat(SIGN + $root) - $to_bits(self)) >> Simd::splat($fraction);
                $from_bits(biased + Simd::splat(START))
            }

            #[inline(always)]
            fn beyond(self, limit: Constant) -> u64
                panics_only_if { 64 < N }
            {
                (!self.abs().simd_le(Self::all(limit))).to_bitmask()
            }

            #[inline(always)]
            fn abnormal(self) -> u64
                panics_only_if { 64 < N }
            {
                const LEAST: $Bits = 1 << $fraction;
                const NORMALS: $Bits = $T::INFINITY.to_bits() - LEAST;
                Simd::splat(NORMALS).simd_le($to_bits(self) - Simd::splat(LEAST)).to_bitmask()
            }
        }
    )*};
}

// The long literal has the bits of the last float below the root of 1/2.
vectors! {
    f32 u32, 0, 23, 0x3f35_04f3, floats_to_bits, bits_to_floats, specs::Numbers::Elementary::Lanes::binary32;
    f64 u64, 1, 52, 0x3fe6_a09e_667f_3bcc, reals_to_words, words_to_reals, specs::Numbers::Elementary::Lanes::binary64;
}
