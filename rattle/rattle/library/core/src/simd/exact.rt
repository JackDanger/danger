// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arithmetic whose result isn't wrapped.

use crate::simd::cmp::SimdPartialEq;
use crate::simd::num::{SimdInt, SimdUint};
use crate::simd::{LaneCount, Simd, SupportedLaneCount};

macro_rules! exact {
    ($($T:ident $exact:path;)*) => {$(
        impl<const N: usize> Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            /// Panics if a lane overflows.
            #[inline]
            pub fn strict_add(self, other: Self) -> Self
                ensures value { result ≡ specs.simd.zip_with ( $exact ).add self other }
                ensures fits { specs.simd_lanes.InEachLane ( $exact ).SumFits self other }
                panics_only_if { 64 < N ⊎ ¬ specs.simd_lanes.InEachLane ( $exact ).SumFits self other }
            {
                let sum = self + other;
                if sum.simd_ne(self.saturating_add(other)).any() {
                    crate::panicking::abort("a strict operation overflowed")
                }
                sum
            }

            /// Panics if a lane overflows.
            #[inline]
            pub fn strict_sub(self, other: Self) -> Self
                ensures value { result ≡ specs.simd.zip_with ( $exact ).sub self other }
                ensures fits { specs.simd_lanes.InEachLane ( $exact ).DifferenceFits self other }
                panics_only_if { 64 < N ⊎ ¬ specs.simd_lanes.InEachLane ( $exact ).DifferenceFits self other }
            {
                let difference = self - other;
                if difference.simd_ne(self.saturating_sub(other)).any() {
                    crate::panicking::abort("a strict operation overflowed")
                }
                difference
            }

            #[inline]
            pub unsafe fn unchecked_add(self, other: Self) -> Self
                requires { specs.simd_lanes.InEachLane ( $exact ).SumFits self other }
                ensures { result ≡ specs.simd.zip_with ( $exact ).add self other }
            {
                self + other
            }

            #[inline]
            pub unsafe fn unchecked_sub(self, other: Self) -> Self
                requires { specs.simd_lanes.InEachLane ( $exact ).DifferenceFits self other }
                ensures { result ≡ specs.simd.zip_with ( $exact ).sub self other }
            {
                self - other
            }

            #[inline]
            pub unsafe fn unchecked_mul(self, other: Self) -> Self
                requires { specs.simd_lanes.InEachLane ( $exact ).ProductFits self other }
                ensures { result ≡ specs.simd.zip_with ( $exact ).mul self other }
            {
                self * other
            }
        }
    )*};
}

exact! {
    u8 specs::Numbers::Lanes::u8;
    u16 specs::Numbers::Lanes::u16;
    u32 specs::Numbers::Lanes::u32;
    u64 specs::Numbers::Lanes::u64;
    i8 specs::Numbers::Lanes::i8;
    i16 specs::Numbers::Lanes::i16;
    i32 specs::Numbers::Lanes::i32;
    i64 specs::Numbers::Lanes::i64;
}
