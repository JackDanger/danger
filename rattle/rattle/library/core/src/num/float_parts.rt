// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A float's class and bytes, and the arithmetic that the operators leave out.

use crate::intrinsics::{choose_bits, rounding_cast};
use crate::num::MaybeNan;
use crate::num::casts::FloatCast;
use crate::num::remainder::{remainder_f32, remainder_f64};
use crate::ops::Sub;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FpCategory {
    Nan,
    Infinite,
    Zero,
    Subnormal,
    Normal,
}

macro_rules! float_parts {
    ($($T:ident $Bits:ident $bytes:literal $remainder:ident $bits_of:path, $of_bits:path);*) => {$(
        impl $T {
            // ---- Classes

            #[inline]
            pub const fn is_normal(self) -> bool {
                matches!(self.classify(), FpCategory::Normal)
            }

            #[inline]
            pub const fn is_subnormal(self) -> bool {
                matches!(self.classify(), FpCategory::Subnormal)
            }

            // ---- Bytes

            #[inline]
            pub const fn to_le_bytes(self) -> [u8; $bytes]
                ensures { result ≡ specs.bits.little_endian $bytes ( $bits_of self) }
            {
                self.to_bits().to_le_bytes()
            }

            #[inline]
            pub const fn to_be_bytes(self) -> [u8; $bytes]
                ensures { result ≡ specs.bits.big_endian $bytes ( $bits_of self) }
            {
                self.to_bits().to_be_bytes()
            }

            #[inline]
            pub const fn to_ne_bytes(self) -> [u8; $bytes]
                ensures { result ≡ specs.bits.little_endian $bytes ( $bits_of self) }
            {
                self.to_bits().to_ne_bytes()
            }

            #[inline]
            pub const fn from_le_bytes(bytes: [u8; $bytes]) -> $T
                ensures { result ≡ $of_bits (specs.bits.of_little_endian bytes) }
            {
                $T::from_bits($Bits::from_le_bytes(bytes))
            }

            #[inline]
            pub const fn from_be_bytes(bytes: [u8; $bytes]) -> $T
                ensures { result ≡ $of_bits (specs.bits.of_big_endian bytes) }
            {
                $T::from_bits($Bits::from_be_bytes(bytes))
            }

            #[inline]
            pub const fn from_ne_bytes(bytes: [u8; $bytes]) -> $T
                ensures { result ≡ $of_bits (specs.bits.of_little_endian bytes) }
            {
                $T::from_bits($Bits::from_ne_bytes(bytes))
            }

            // ---- Whole numbers

            /// It is the saturating cast, so it has no precondition here.
            #[inline]
            pub unsafe fn to_int_unchecked<Int>(self) -> Int
            where
                $T: FloatCast<Int>,
            {
                FloatCast::cast(self)
            }

            // ---- Arithmetic

            /// `self - other`, or 0 if that is negative.
            #[inline]
            pub fn abs_sub(self, other: $T) -> $T {
                if self <= other { 0.0 } else { self.sub(other) }
            }

            // ---- Arithmetic that may be reordered, though it never is

            #[inline]
            pub const fn algebraic_add(self, other: $T) -> $T {
                choose_bits(rounding_cast::<_, MaybeNan<$T>>(self) + rounding_cast(other))
            }

            #[inline]
            pub const fn algebraic_sub(self, other: $T) -> $T {
                choose_bits(rounding_cast::<_, MaybeNan<$T>>(self) - rounding_cast(other))
            }

            #[inline]
            pub const fn algebraic_mul(self, other: $T) -> $T {
                choose_bits(rounding_cast::<_, MaybeNan<$T>>(self) * rounding_cast(other))
            }

            #[inline]
            pub const fn algebraic_div(self, other: $T) -> $T {
                choose_bits(rounding_cast::<_, MaybeNan<$T>>(self) / rounding_cast(other))
            }

            #[inline]
            pub const fn algebraic_rem(self, other: $T) -> $T {
                $remainder(self, other)
            }
        }
    )*};
}

float_parts! {
    f32 u32 4 remainder_f32 specs::Numbers::Bits::of_f32, specs::Numbers::Bits::to_f32;
    f64 u64 8 remainder_f64 specs::Numbers::F64::to_bits, specs::Numbers::F64::from_bits
}
