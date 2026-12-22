// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors of floats. An operator can't ask for a proof, so a lane may be a NaN, with any bits.

use crate::intrinsics;
use crate::num::elementary::lanes::{Cos, Exp, Exp2, Ln, Log2, Log10, Sin, of_narrow, of_wide};
use crate::ops::{Add, Div, Mul, Neg, Sub};
use crate::simd::cmp::SimdPartialOrd;
use crate::simd::num::{SimdFloat, StdFloat};
use crate::simd::{LaneCount, Mask, Select, Simd, SupportedLaneCount};

macro_rules! floats {
    ($($T:ident $M:ident $apply:ident $lane:path, $format:path;)*) => {$(
        impl<const N: usize> SimdFloat for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Scalar = $T;
            type Mask = Mask<$M, N>;

            ghost lane = { $lane };
            ghost lanes = { λ vector. vector };
            ghost number = { λ scalar. scalar };
            ghost bools = { specs.simd.bools };

            #[inline]
            fn abs(self) -> Self {
                intrinsics::simd_abs(self)
            }

            #[inline]
            fn is_nan(self) -> Mask<$M, N> {
                Mask { lanes: intrinsics::simd_ne(self, self) }
            }

            #[inline]
            fn simd_min(self, other: Self) -> Self {
                other.is_nan().select(self, self.simd_lt(other).select(self, other))
            }

            #[inline]
            fn simd_max(self, other: Self) -> Self {
                other.is_nan().select(self, self.simd_gt(other).select(self, other))
            }

            #[inline]
            fn reduce_sum(self) -> $T {
                intrinsics::simd_fold_add(-0.0, self)
            }

            #[inline]
            fn reduce_product(self) -> $T {
                intrinsics::simd_fold_mul(1.0, self)
            }
        }

        impl<const N: usize> StdFloat for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost format = { $format };
            ghost lane = { $lane };
            ghost lanes = { λ vector. vector };

            #[inline]
            fn mul_add(self, factor: Self, term: Self) -> Self {
                intrinsics::simd_mul_add(self, factor, term)
            }

            #[inline]
            fn sqrt(self) -> Self {
                intrinsics::simd_sqrt(self)
            }

            #[inline]
            fn floor(self) -> Self {
                intrinsics::simd_floor(self)
            }

            #[inline]
            fn ceil(self) -> Self {
                intrinsics::simd_ceil(self)
            }

            #[inline]
            fn trunc(self) -> Self {
                intrinsics::simd_trunc(self)
            }

            #[inline]
            fn round(self) -> Self {
                intrinsics::simd_round(self)
            }

            #[inline(always)]
            fn exp(self) -> Self {
                $apply::<Exp, N>(self)
            }

            #[inline(always)]
            fn exp2(self) -> Self {
                $apply::<Exp2, N>(self)
            }

            #[inline(always)]
            fn ln(self) -> Self {
                $apply::<Ln, N>(self)
            }

            #[inline(always)]
            fn log2(self) -> Self {
                $apply::<Log2, N>(self)
            }

            #[inline(always)]
            fn log10(self) -> Self {
                $apply::<Log10, N>(self)
            }

            #[inline(always)]
            fn sin(self) -> Self {
                $apply::<Sin, N>(self)
            }

            #[inline(always)]
            fn cos(self) -> Self {
                $apply::<Cos, N>(self)
            }
        }

        impl<const N: usize> Add for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. specs.simd.floats result ≡ specs.simd.zip_with ( $lane ).add a b };

            #[inline]
            fn add(self, other: Self) -> Self {
                intrinsics::simd_add(self, other)
            }
        }

        impl<const N: usize> Sub for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. specs.simd.floats result ≡ specs.simd.zip_with ( $lane ).sub a b };

            #[inline]
            fn sub(self, other: Self) -> Self {
                intrinsics::simd_sub(self, other)
            }
        }

        impl<const N: usize> Mul for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. specs.simd.floats result ≡ specs.simd.zip_with ( $lane ).mul a b };

            #[inline]
            fn mul(self, other: Self) -> Self {
                intrinsics::simd_mul(self, other)
            }
        }

        impl<const N: usize> Div for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ a b result. specs.simd.floats result ≡ specs.simd.zip_with ( $lane ).div a b };

            #[inline]
            fn div(self, other: Self) -> Self {
                intrinsics::simd_div(self, other)
            }
        }

        impl<const N: usize> Neg for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Output = Self;

            ghost gives = { λ vector result. result ≡ specs.simd.map ( $lane ).neg vector };

            #[inline]
            fn neg(self) -> Self {
                intrinsics::simd_neg(self)
            }
        }
    )*};
}

floats! {
    f32 i32 of_narrow specs::Numbers::Simd::f32, specs::Numbers::Elementary::Lanes::binary32;
    f64 i64 of_wide specs::Numbers::Simd::f64, specs::Numbers::Elementary::Lanes::binary64;
}
