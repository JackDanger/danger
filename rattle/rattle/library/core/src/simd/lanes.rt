// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What vectors of integers and of floats both have. `specs/Numbers/Simd.antt` says what each operation does in one lane.

use crate::intrinsics;
use crate::simd::cmp::{SimdPartialEq, SimdPartialOrd};
use crate::simd::{LaneCount, Lanes, Mask, Select, Simd, SupportedLaneCount, shuffles};

macro_rules! select {
    ($T:ident: $($M:ident)*) => {$(
        impl<const N: usize> Select<Simd<$T, N>> for Mask<$M, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost gives = { λ mask a b result. result ≡ specs.simd.select_lanes (specs.simd.bools mask) a b };

            #[inline]
            fn select(self, true_values: Simd<$T, N>, false_values: Simd<$T, N>) -> Simd<$T, N> {
                intrinsics::simd_select(self.lanes, true_values, false_values)
            }
        }
    )*};
}

macro_rules! arrays {
    ($($T:ident: $($count:literal)*;)*) => {$(
        // These are total by the trait's specs. A method that has a spec can't also have the crate's `#![total]`.
        impl<const N: usize> Lanes<N> for $T
        where
            LaneCount<N>: SupportedLaneCount,
        {
            #[inline]
            #[partial]
            fn splat(value: $T) -> Simd<$T, N> {
                intrinsics::simd_splat(value)
            }

            #[inline]
            #[partial]
            fn from_array(array: [$T; N]) -> Simd<$T, N> {
                intrinsics::simd_from_array(array)
            }

            #[inline]
            #[partial]
            fn to_array(vector: Simd<$T, N>) -> [$T; N] {
                intrinsics::simd_to_array(vector)
            }

            #[inline]
            #[partial]
            fn reverse_lanes(vector: Simd<$T, N>) -> Option<Simd<$T, N>> {
                match N {
                    $($count => Some(shuffles::reversed::<$T, N, $count>(vector)),)*
                    _ => None,
                }
            }

            #[inline]
            #[partial]
            fn rotate_lanes(vector: Simd<$T, N>, by: usize, is_left: bool) -> Option<Simd<$T, N>> {
                if by >= N {
                    return None;
                }
                match N {
                    $($count => Some(shuffles::rotated::<$T, N, $count>(vector, by, is_left)),)*
                    _ => None,
                }
            }

            #[inline]
            #[partial]
            fn interleave_lanes(
                first: Simd<$T, N>,
                second: Simd<$T, N>,
            ) -> Option<(Simd<$T, N>, Simd<$T, N>)> {
                match N {
                    $($count => Some(shuffles::woven::<$T, N, $count>(first, second)),)*
                    _ => None,
                }
            }

            #[inline]
            #[partial]
            fn deinterleave_lanes(
                first: Simd<$T, N>,
                second: Simd<$T, N>,
            ) -> Option<(Simd<$T, N>, Simd<$T, N>)> {
                match N {
                    $($count => Some(shuffles::alternate::<$T, N, $count>(first, second)),)*
                    _ => None,
                }
            }
        }
    )*};
}

// With the counts that have shuffles.
arrays! {
    u8: 16 32;
    u16: 8 16;
    u32: 4 8;
    u64: 2 4;
    usize: 2;
    i8: 16 32;
    i16: 8 16;
    i32: 4 8;
    i64: 2 4;
    f32: 4 8;
    f64: 2 4;
}

macro_rules! lanes {
    ($($T:ident $M:ident $lane:path;)*) => {$(
        impl<const N: usize> SimdPartialEq for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            type Mask = Mask<$M, N>;

            ghost bools = { specs.simd.bools };
            ghost equal = { specs.simd.zip_with ( $lane ).eq };

            #[inline]
            fn simd_eq(self, other: Self) -> Mask<$M, N> {
                Mask { lanes: intrinsics::simd_eq(self, other) }
            }

            #[inline]
            fn simd_ne(self, other: Self) -> Mask<$M, N> {
                Mask { lanes: intrinsics::simd_ne(self, other) }
            }
        }

        impl<const N: usize> SimdPartialOrd for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost less = { specs.simd.zip_with ( $lane ).lt };
            ghost at_most = { specs.simd.zip_with ( $lane ).le };

            #[inline]
            fn simd_lt(self, other: Self) -> Mask<$M, N> {
                Mask { lanes: intrinsics::simd_lt(self, other) }
            }

            #[inline]
            fn simd_le(self, other: Self) -> Mask<$M, N> {
                Mask { lanes: intrinsics::simd_le(self, other) }
            }

            #[inline]
            fn simd_gt(self, other: Self) -> Mask<$M, N> {
                Mask { lanes: intrinsics::simd_gt(self, other) }
            }

            #[inline]
            fn simd_ge(self, other: Self) -> Mask<$M, N> {
                Mask { lanes: intrinsics::simd_ge(self, other) }
            }
        }

        impl<const N: usize> PartialEq for Simd<$T, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost eq = { specs.cmp.list_eq ( $lane ).eq };

            #[inline]
            fn eq(&self, other: &Self) -> bool
                panics_only_if { 64 < N }
            {
                self.simd_eq(*other).all()
            }
        }

        select!($T: i8 i16 i32 i64);
    )*};
}

lanes! {
    u8 i8 specs::Numbers::Simd::u8;
    u16 i16 specs::Numbers::Simd::u16;
    u32 i32 specs::Numbers::Simd::u32;
    u64 i64 specs::Numbers::Simd::u64;
    i8 i8 specs::Numbers::Simd::i8;
    i16 i16 specs::Numbers::Simd::i16;
    i32 i32 specs::Numbers::Simd::i32;
    i64 i64 specs::Numbers::Simd::i64;
    f32 i32 specs::Numbers::Simd::f32;
    f64 i64 specs::Numbers::Simd::f64;
}
