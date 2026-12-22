// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors of integers. `specs/Numbers/Simd.antt` says what each operation does in one lane.

use crate::intrinsics;
use crate::ops::{Add, BitAnd, BitOr, BitXor, Mul, Neg, Not, Shl, Shr, Sub};
use crate::simd::cmp::{SimdOrd, SimdPartialOrd};
use crate::simd::num::{SimdInt, SimdUint};
use crate::simd::{LaneCount, Mask, Simd, SupportedLaneCount};

macro_rules! integers {
    ($($T:ident $lane:path;)*) => {$(
        impl<const N: usize> SimdOrd for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost lesser = { specs.simd.zip_with ( $lane ).min };
            ghost greater = { specs.simd.zip_with ( $lane ).max };

            #[inline]
            fn simd_min(self, other: Self) -> Self {
                intrinsics::simd_min(self, other)
            }

            #[inline]
            fn simd_max(self, other: Self) -> Self {
                intrinsics::simd_max(self, other)
            }

            #[inline]
            fn simd_clamp(self, low: Self, high: Self) -> Self
                panics_only_if { 64 < N ⊎ (specs.simd.any (specs.simd.zip_with ( $lane ).lt high low) ≡ true) }
            {
                if low.simd_gt(high).any() {
                    abort();
                }
                intrinsics::simd_min(intrinsics::simd_max(self, low), high)
            }
        }

        impl<const N: usize> Add for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. result ≡ specs.simd.zip_with ( $lane ).add a b };

            #[inline]
            fn add(self, other: Self) -> Self {
                intrinsics::simd_wrapping_add(self, other)
            }
        }

        impl<const N: usize> Sub for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. result ≡ specs.simd.zip_with ( $lane ).sub a b };

            #[inline]
            fn sub(self, other: Self) -> Self {
                intrinsics::simd_wrapping_sub(self, other)
            }
        }

        impl<const N: usize> Mul for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. result ≡ specs.simd.zip_with ( $lane ).mul a b };

            #[inline]
            fn mul(self, other: Self) -> Self {
                intrinsics::simd_wrapping_mul(self, other)
            }
        }

        impl<const N: usize> BitAnd for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. result ≡ specs.simd.zip_with ( $lane ).and a b };

            #[inline]
            fn bitand(self, other: Self) -> Self {
                intrinsics::simd_and(self, other)
            }
        }

        impl<const N: usize> BitOr for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. result ≡ specs.simd.zip_with ( $lane ).or a b };

            #[inline]
            fn bitor(self, other: Self) -> Self {
                intrinsics::simd_or(self, other)
            }
        }

        impl<const N: usize> BitXor for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. result ≡ specs.simd.zip_with ( $lane ).xor a b };

            #[inline]
            fn bitxor(self, other: Self) -> Self {
                intrinsics::simd_xor(self, other)
            }
        }

        impl<const N: usize> Shl for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. result ≡ specs.simd.zip_with ( $lane ).shl a b };

            #[inline]
            fn shl(self, other: Self) -> Self {
                intrinsics::simd_shl(self, other)
            }
        }

        impl<const N: usize> Shr for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. result ≡ specs.simd.zip_with ( $lane ).shr a b };

            #[inline]
            fn shr(self, other: Self) -> Self {
                intrinsics::simd_shr(self, other)
            }
        }

        impl<const N: usize> Not for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ vector result. result ≡ specs.simd.map ( $lane ).not vector };

            #[inline]
            fn not(self) -> Self {
                intrinsics::simd_not(self)
            }
        }
    )*};
}

integers! {
    u8 specs::Numbers::Simd::u8;
    u16 specs::Numbers::Simd::u16;
    u32 specs::Numbers::Simd::u32;
    u64 specs::Numbers::Simd::u64;
    i8 specs::Numbers::Simd::i8;
    i16 specs::Numbers::Simd::i16;
    i32 specs::Numbers::Simd::i32;
    i64 specs::Numbers::Simd::i64;
}

macro_rules! unsigned {
    ($($T:ident $lane:path;)*) => {$(
        impl<const N: usize> SimdUint for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Scalar = $T;

            ghost lane = { $lane };
            ghost lanes = { λ vector. vector };

            #[inline]
            fn wrapping_neg(self) -> Self {
                intrinsics::simd_wrapping_sub(intrinsics::simd_splat(0), self)
            }

            #[inline]
            fn abs_diff(self, other: Self) -> Self {
                intrinsics::simd_wrapping_sub(intrinsics::simd_max(self, other), intrinsics::simd_min(self, other))
            }

            #[inline]
            fn saturating_add(self, other: Self) -> Self {
                intrinsics::simd_saturating_add(self, other)
            }

            #[inline]
            fn saturating_sub(self, other: Self) -> Self {
                intrinsics::simd_saturating_sub(self, other)
            }

            #[inline]
            fn reduce_sum(self) -> $T {
                intrinsics::simd_fold_wrapping_add(0, self)
            }

            #[inline]
            fn reduce_product(self) -> $T {
                intrinsics::simd_fold_wrapping_mul(1, self)
            }

            #[inline]
            fn reduce_min(self) -> $T {
                intrinsics::simd_fold_min($T::MAX, self)
            }

            #[inline]
            fn reduce_max(self) -> $T {
                intrinsics::simd_fold_max($T::MIN, self)
            }

            #[inline]
            fn reduce_and(self) -> $T {
                intrinsics::simd_fold_and(!0, self)
            }

            #[inline]
            fn reduce_or(self) -> $T {
                intrinsics::simd_fold_or(0, self)
            }

            #[inline]
            fn reduce_xor(self) -> $T {
                intrinsics::simd_fold_xor(0, self)
            }
        }
    )*};
}

unsigned! {
    u8 specs::Numbers::Simd::u8;
    u16 specs::Numbers::Simd::u16;
    u32 specs::Numbers::Simd::u32;
    u64 specs::Numbers::Simd::u64;
}

macro_rules! signed {
    ($($T:ident $lane:path;)*) => {$(
        impl<const N: usize> SimdInt for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Scalar = $T;
            type Mask = Mask<$T, N>;

            ghost lane = { $lane };
            ghost lanes = { λ vector. vector };
            ghost bools = { specs.simd.bools };

            #[inline]
            fn abs(self) -> Self {
                intrinsics::simd_wrapping_abs(self)
            }

            #[inline]
            fn saturating_neg(self) -> Self {
                intrinsics::simd_saturating_sub(intrinsics::simd_splat(0), self)
            }

            #[inline]
            fn is_positive(self) -> Mask<$T, N> {
                Mask { lanes: intrinsics::simd_lt(intrinsics::simd_splat(0), self) }
            }

            #[inline]
            fn is_negative(self) -> Mask<$T, N> {
                Mask { lanes: intrinsics::simd_gt(intrinsics::simd_splat(0), self) }
            }

            #[inline]
            fn saturating_add(self, other: Self) -> Self {
                intrinsics::simd_saturating_add(self, other)
            }

            #[inline]
            fn saturating_sub(self, other: Self) -> Self {
                intrinsics::simd_saturating_sub(self, other)
            }

            #[inline]
            fn reduce_sum(self) -> $T {
                intrinsics::simd_fold_wrapping_add(0, self)
            }

            #[inline]
            fn reduce_product(self) -> $T {
                intrinsics::simd_fold_wrapping_mul(1, self)
            }

            #[inline]
            fn reduce_min(self) -> $T {
                intrinsics::simd_fold_min($T::MAX, self)
            }

            #[inline]
            fn reduce_max(self) -> $T {
                intrinsics::simd_fold_max($T::MIN, self)
            }

            #[inline]
            fn reduce_and(self) -> $T {
                intrinsics::simd_fold_and(!0, self)
            }

            #[inline]
            fn reduce_or(self) -> $T {
                intrinsics::simd_fold_or(0, self)
            }

            #[inline]
            fn reduce_xor(self) -> $T {
                intrinsics::simd_fold_xor(0, self)
            }
        }

        impl<const N: usize> Neg for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ vector result. result ≡ specs.simd.map (( $lane ).sub (pos 0)) vector };

            #[inline]
            fn neg(self) -> Self {
                intrinsics::simd_wrapping_sub(intrinsics::simd_splat(0), self)
            }
        }
    )*};
}

signed! {
    i8 specs::Numbers::Simd::i8;
    i16 specs::Numbers::Simd::i16;
    i32 specs::Numbers::Simd::i32;
    i64 specs::Numbers::Simd::i64;
}

impl<const N: usize> Simd<u8, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    /// The lane at each index, or 0 if that is past the end.
    #[inline]
    pub fn swizzle_dyn(self, indices: Self) -> Self
        ensures { result ≡ specs.simd.map (λ index. specs.simd.get_or self index 0) indices }
    {
        intrinsics::simd_swizzle(self, indices)
    }
}
