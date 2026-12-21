// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts between vectors.

use crate::intrinsics;
use crate::num::casts::FloatCast;
use crate::simd::{LaneCount, Lanes, Simd, SimdElement, SupportedLaneCount};

/// `N` lanes of this type can be cast to `U`.
pub trait CastLanes<U: SimdElement, const N: usize>: SimdElement
where
    LaneCount<N>: SupportedLaneCount,
{
    ghost cast: { Self → U };

    fn cast(vector: Simd<Self, N>) -> Simd<U, N>
        ensures { result ≡ specs.simd.map cast vector };
}

impl<T: SimdElement, const N: usize> Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    /// It casts each lane as `as` does. An integer that doesn't fit another keeps its low bits, and a float
    /// saturates. A NaN in another format is `NAN`.
    #[inline]
    pub fn cast<U: SimdElement>(self) -> Simd<U, N>
    where
        T: CastLanes<U, N>,
        ensures { result ≡ specs.simd.map T-CastLanes.cast self }
    {
        T::cast(self)
    }
}

macro_rules! casts {
    ($T:ident $from:path => $U:ident $to:path) => {
        impl<const N: usize> CastLanes<$U, N> for $T
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost cast = { λ x. ( $to ).from_number (( $from ).to_number x) };

            #[inline]
            fn cast(vector: Simd<$T, N>) -> Simd<$U, N> {
                intrinsics::simd_truncating_cast(vector)
            }
        }
    };
    ($($T:ident $from:path;)*) => {$(
        casts!($T $from => u8 specs::Numbers::Simd::u8);
        casts!($T $from => u16 specs::Numbers::Simd::u16);
        casts!($T $from => u32 specs::Numbers::Simd::u32);
        casts!($T $from => u64 specs::Numbers::Simd::u64);
        casts!($T $from => i8 specs::Numbers::Simd::i8);
        casts!($T $from => i16 specs::Numbers::Simd::i16);
        casts!($T $from => i32 specs::Numbers::Simd::i32);
        casts!($T $from => i64 specs::Numbers::Simd::i64);
    )*};
}

casts! {
    u8 specs::Numbers::Simd::u8;
    u16 specs::Numbers::Simd::u16;
    u32 specs::Numbers::Simd::u32;
    u64 specs::Numbers::Simd::u64;
    i8 specs::Numbers::Simd::i8;
    i16 specs::Numbers::Simd::i16;
    i32 specs::Numbers::Simd::i32;
    i64 specs::Numbers::Simd::i64;
}

macro_rules! same_bits {
    ($($Unsigned:ident $Signed:ident $bits:literal;)*) => {$(
        impl<const N: usize> Simd<$Unsigned, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            /// Each lane keeps its bits.
            #[inline]
            pub fn cast_signed(self) -> Simd<$Signed, N>
                ensures lanes { result ≡ specs.simd.map (specs.int.signed $bits ) self }
                ensures back { specs.simd.map (specs.int.unsigned $bits ) result ≡ self }
            {
                self.cast()
            }
        }

        impl<const N: usize> Simd<$Signed, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            /// Each lane keeps its bits.
            #[inline]
            pub fn cast_unsigned(self) -> Simd<$Unsigned, N>
                ensures { result ≡ specs.simd.map (specs.int.unsigned $bits ) self }
            {
                self.cast()
            }
        }
    )*};
}

same_bits! {
    u8 i8 8;
    u16 i16 16;
    u32 i32 32;
    u64 i64 64;
}

// ---- With floats, a lane at a time, since MIR has no such operation on vectors

trait CastLane<U> {
    ghost cast: { Self → U };

    fn cast_lane(self) -> U
        ensures { result ≡ cast self };
}

#[inline]
fn by_lane<T: Lanes<N> + CastLane<U>, U: Lanes<N>, const N: usize>(
    vector: Simd<T, N>,
    any: U,
) -> Simd<U, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { result ≡ specs.simd.map T-CastLane.cast vector }
{
    let from = vector.to_array();
    let (mut to, mut i) = ([any; N], 0);
    while i < N {
        to[i] = from[i].cast_lane();
        i += 1;
    }
    Simd::from_array(to)
}

macro_rules! with_integers {
    ($nearest:path, $saturated:path: $($T:ident $bits:literal)*) => {$(
        with_integers!($T $bits, f32 specs::Numbers::F64::Methods::binary32, $nearest, $saturated);
        with_integers!($T $bits, f64 specs::Numbers::F64::Methods::binary64, $nearest, $saturated);
    )*};
    ($T:ident $bits:literal, $Float:ident $format:path, $nearest:path, $saturated:path) => {
        impl CastLane<$Float> for $T {
            ghost cast = { $nearest $format };

            #[inline]
            fn cast_lane(self) -> $Float {
                intrinsics::rounding_cast(self)
            }
        }

        impl<const N: usize> CastLanes<$Float, N> for $T
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost cast = { $nearest $format };

            #[inline]
            fn cast(vector: Simd<$T, N>) -> Simd<$Float, N> {
                by_lane(vector, 0.0)
            }
        }

        impl CastLane<$T> for $Float {
            ghost cast = { $saturated $bits };

            #[inline]
            fn cast_lane(self) -> $T {
                intrinsics::saturating_cast(self)
            }
        }

        impl<const N: usize> CastLanes<$T, N> for $Float
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost cast = { $saturated $bits };

            #[inline]
            fn cast(vector: Simd<$Float, N>) -> Simd<$T, N> {
                by_lane(vector, 0)
            }
        }
    };
}

with_integers! {
    specs::Numbers::Simd::nearest_to_unsigned, specs::Numbers::Int::Conversions::float_as_unsigned:
    u8 8 u16 16 u32 32 u64 64
}
with_integers! {
    specs::Numbers::Simd::nearest_to_signed, specs::Numbers::Int::Conversions::float_as_signed:
    i8 8 i16 16 i32 32 i64 64
}

macro_rules! between_formats {
    ($($T:ident => $U:ident $format:path;)*) => {$(
        impl CastLane<$U> for $T {
            ghost cast = { specs.simd.rounded $format };

            #[inline]
            fn cast_lane(self) -> $U {
                let cast: $U = FloatCast::cast(self);
                if cast.is_nan() { <$U>::NAN } else { cast }
            }
        }

        impl<const N: usize> CastLanes<$U, N> for $T
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost cast = { specs.simd.rounded $format };

            #[inline]
            fn cast(vector: Simd<$T, N>) -> Simd<$U, N> {
                by_lane(vector, 0.0)
            }
        }

        impl<const N: usize> CastLanes<$T, N> for $T
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost cast = { λ x. x };

            #[inline]
            fn cast(vector: Simd<$T, N>) -> Simd<$T, N> {
                vector
            }
        }
    )*};
}

between_formats! {
    f32 => f64 specs::Numbers::F64::Methods::binary64;
    f64 => f32 specs::Numbers::F64::Methods::binary32;
}

// ---- A float's bits

#[inline]
pub(crate) fn bits_to_floats<const N: usize>(bits: Simd<u32, N>) -> Simd<f32, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { result ≡ specs.simd.map specs.bits.to_f32 bits }
{
    unsafe { intrinsics::transmute(bits) }
}

#[inline]
pub(crate) fn floats_to_bits<const N: usize>(floats: Simd<f32, N>) -> Simd<u32, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { floats ≡ specs.simd.map specs.bits.to_f32 result }
{
    unsafe { intrinsics::transmute(floats) }
}

#[inline]
pub(crate) fn words_to_reals<const N: usize>(bits: Simd<u64, N>) -> Simd<f64, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { result ≡ specs.simd.map specs.f64.from_bits bits }
{
    unsafe { intrinsics::transmute(bits) }
}

#[inline]
pub(crate) fn reals_to_words<const N: usize>(floats: Simd<f64, N>) -> Simd<u64, N>
where
    LaneCount<N>: SupportedLaneCount,
    ensures { floats ≡ specs.simd.map specs.f64.from_bits result }
{
    unsafe { intrinsics::transmute(floats) }
}

// ---- A word's halves

#[inline]
pub(crate) fn halves_to_words(halves: Simd<u32, 8>) -> Simd<u64, 4>
    ensures { halves ≡ specs.wide_model.halves result }
{
    unsafe { intrinsics::transmute(halves) }
}

#[inline]
pub(crate) fn words_to_halves(words: Simd<u64, 4>) -> Simd<u32, 8>
    ensures { result ≡ specs.wide_model.halves words }
{
    unsafe { intrinsics::transmute(words) }
}
