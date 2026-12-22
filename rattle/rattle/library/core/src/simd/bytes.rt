// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector of integers as its bytes.

use crate::intrinsics::transmute;
use crate::simd::{LaneCount, Simd, SupportedLaneCount};
use crate::slice::{chunk_at_mut, read_array};

pub trait ToBytes {
    type Bytes;

    ghost has_bytes: { Self → Self-Bytes → Type 0 };

    fn to_le_bytes(self) -> Self::Bytes
        ensures { has_bytes self result };

    fn from_le_bytes(bytes: Self::Bytes) -> Self
        ensures { has_bytes result bytes };
}

#[inline]
pub(super) fn put<const SIZE: usize>(bytes: &mut [u8], start: usize, lane: [u8; SIZE])
    requires { start + SIZE ≤ length bytes.old }
    ensures own { take SIZE (drop start bytes.new) ≡ lane }
    ensures earlier { (at : ℕ) → at + SIZE ≤ start → take SIZE (drop at bytes.new) ≡ take SIZE (drop at bytes.old) }
{
    *chunk_at_mut(bytes, start) = lane;
}

macro_rules! to_bytes {
    ($T:ident $size:literal, $to:ident $from:ident, $as_bytes:ident $as_lanes:ident: $($lanes:literal $bytes:literal),*) => {
        /// It also gives the number that the bytes 1 and 0 make, as `slice/loading.rt` does.
        #[inline(always)]
        fn $as_bytes<const N: usize, const M: usize>(lanes: Simd<$T, N>) -> (Simd<u8, M>, u16)
        where
            LaneCount<N>: SupportedLaneCount,
            LaneCount<M>: SupportedLaneCount
            requires { M ≡ $size * N }
            ensures { result.1 ≡ 1 → specs.simd.HasBytes $size N lanes result.0 }
        {
            unsafe { (transmute(lanes), transmute([1u8, 0u8])) }
        }

        #[inline(always)]
        fn $as_lanes<const N: usize, const M: usize>(bytes: Simd<u8, M>) -> (Simd<$T, N>, u16)
        where
            LaneCount<N>: SupportedLaneCount,
            LaneCount<M>: SupportedLaneCount
            requires { M ≡ $size * N }
            ensures { result.1 ≡ 1 → specs.simd.HasBytes $size N result.0 bytes }
        {
            unsafe { (transmute(bytes), transmute([1u8, 0u8])) }
        }

        /// For a machine that has the highest byte first.
        #[cold]
        #[inline(never)]
        fn $to<const N: usize, const M: usize>(lanes: [$T; N]) -> [u8; M]
            requires { M ≡ $size * N }
            ensures { specs.simd.HasBytes $size N lanes result }
        {
            let (mut bytes, mut i) = ([0; M], 0);
            while i < N {
                put(bytes.as_mut_slice(), $size * i, lanes[i].to_le_bytes());
                i += 1;
            }
            bytes
        }

        #[cold]
        #[inline(never)]
        fn $from<const N: usize, const M: usize>(bytes: [u8; M]) -> [$T; N]
            requires { M ≡ $size * N }
            ensures { specs.simd.HasBytes $size N result bytes }
        {
            let (mut lanes, mut i) = ([0; N], 0);
            while i < N {
                let own = bytes.as_slice().split_at($size * i).1.split_at($size).0;
                lanes[i] = $T::from_le_bytes(read_array(own));
                i += 1;
            }
            lanes
        }

        $(impl ToBytes for Simd<$T, $lanes> {
            type Bytes = Simd<u8, $bytes>;

            ghost has_bytes = { specs.simd.HasBytes $size $lanes };

            #[inline(always)]
            fn to_le_bytes(self) -> Simd<u8, $bytes> {
                let (bytes, order) = $as_bytes(self);
                if order == 1 { bytes } else { Simd::from_array($to(self.to_array())) }
            }

            #[inline(always)]
            fn from_le_bytes(bytes: Simd<u8, $bytes>) -> Self {
                let (lanes, order) = $as_lanes(bytes);
                if order == 1 { lanes } else { Simd::from_array($from(bytes.to_array())) }
            }
        })*
    };
}

to_bytes!(u16 2, split_u16 join_u16, bytes_of_u16 lanes_of_u16: 1 2, 2 4, 4 8, 8 16, 16 32, 32 64);
to_bytes!(u32 4, split_u32 join_u32, bytes_of_u32 lanes_of_u32: 1 4, 2 8, 4 16, 8 32, 16 64);
to_bytes!(u64 8, split_u64 join_u64, bytes_of_u64 lanes_of_u64: 1 8, 2 16, 4 32, 8 64);

/// A signed lane has the bytes of its two's complement.
macro_rules! signed_to_bytes {
    ($T:ident $Unsigned:ident $size:literal $bits:literal: $($lanes:literal $bytes:literal),*) => {$(
        impl ToBytes for Simd<$T, $lanes> {
            type Bytes = Simd<u8, $bytes>;

            ghost has_bytes = {
                λ lanes. specs.simd.HasBytes $size $lanes (specs.simd.map (specs.int.unsigned $bits ) lanes)
            };

            #[inline(always)]
            fn to_le_bytes(self) -> Simd<u8, $bytes> {
                self.cast_unsigned().to_le_bytes()
            }

            #[inline(always)]
            fn from_le_bytes(bytes: Simd<u8, $bytes>) -> Self {
                Simd::<$Unsigned, $lanes>::from_le_bytes(bytes).cast_signed()
            }
        }
    )*};
}

signed_to_bytes!(i16 u16 2 16: 1 2, 2 4, 4 8, 8 16, 16 32, 32 64);
signed_to_bytes!(i32 u32 4 32: 1 4, 2 8, 4 16, 8 32, 16 64);
signed_to_bytes!(i64 u64 8 64: 1 8, 2 16, 4 32, 8 64);

impl<const N: usize> ToBytes for Simd<u8, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    type Bytes = Self;

    ghost has_bytes = { λ lanes bytes. bytes ≡ lanes };

    #[inline]
    fn to_le_bytes(self) -> Self {
        self
    }

    #[inline]
    fn from_le_bytes(bytes: Self) -> Self {
        bytes
    }
}

impl<const N: usize> ToBytes for Simd<i8, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    type Bytes = Simd<u8, N>;

    ghost has_bytes = { λ lanes bytes. bytes ≡ specs.simd.map (specs.int.unsigned 8) lanes };

    #[inline]
    fn to_le_bytes(self) -> Simd<u8, N> {
        self.cast_unsigned()
    }

    #[inline]
    fn from_le_bytes(bytes: Simd<u8, N>) -> Self {
        bytes.cast_signed()
    }
}
