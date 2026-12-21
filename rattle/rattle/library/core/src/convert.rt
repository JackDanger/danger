// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conversions between types.

mod fallible;
mod references;

pub use fallible::{Infallible, TryFrom, TryInto};
pub use references::{AsMut, AsMutSlice, AsRef, AsSlice, AsStr};

use crate::intrinsics;
use crate::num::MaybeNan;

#[inline]
pub const fn identity<T>(value: T) -> T
    ensures { result ≡ value }
{
    value
}

/// `?` calls this on an error whose type isn't the function's own.
#[lang = "from"]
#[default_in_dyn]
pub trait From<T> {
    ghost from_gives: { T → Self → Type 0 } = { λ _ _. ⊤ };

    fn from(value: T) -> Self
        ensures { from_gives value result };
}

#[lang = "into"]
#[default_in_dyn]
pub trait Into<T> {
    ghost into_gives: { Self → T → Type 0 } = { λ _ _. ⊤ };

    fn into(self) -> T
        ensures { into_gives self result };
}

impl<T> From<T> for T {
    ghost from_gives = { λ value result. result ≡ value };

    #[inline]
    fn from(value: T) -> T {
        value
    }
}

/// This serves each pair of types that has no impl of its own.
#[lang = "into_by_from"]
impl<T, U: From<T>> Into<U> for T {
    ghost into_gives = { U-From.from_gives };

    #[inline]
    fn into(self) -> U {
        U::from(self)
    }
}

// ---- Between numbers, where nothing is lost

macro_rules! lossless {
    ($Gives:path, $From:ident => $($To:ident)*) => {$(
        impl From<$From> for $To {
            ghost from_gives = { $Gives };

            #[inline]
            fn from(value: $From) -> $To {
                intrinsics::truncating_cast(value)
            }
        }
    )*};
}

lossless!(specs::Numbers::Int::SameUnsigned, u8 => u16 u32 u64 u128 usize char);
lossless!(specs::Numbers::Int::SameUnsigned, u16 => u32 u64 u128 usize);
lossless!(specs::Numbers::Int::SameUnsigned, u32 => u64 u128);
lossless!(specs::Numbers::Int::SameUnsigned, u64 => u128);
lossless!(specs::Numbers::Int::SameUnsigned, char => u32 u64 u128);
lossless!(specs::Numbers::Int::MadeSigned, u8 => i16 i32 i64 i128 isize);
lossless!(specs::Numbers::Int::MadeSigned, u16 => i32 i64 i128);
lossless!(specs::Numbers::Int::MadeSigned, u32 => i64 i128);
lossless!(specs::Numbers::Int::MadeSigned, u64 => i128);
lossless!(specs::Numbers::Int::SameSigned, i8 => i16 i32 i64 i128 isize);
lossless!(specs::Numbers::Int::SameSigned, i16 => i32 i64 i128 isize);
lossless!(specs::Numbers::Int::SameSigned, i32 => i64 i128);
lossless!(specs::Numbers::Int::SameSigned, i64 => i128);

macro_rules! to_float {
    ($Gives:path, $To:ident $format:path: $($From:ident)*) => {$(
        impl From<$From> for $To {
            ghost from_gives = { $Gives ( $format ) };

            #[inline]
            fn from(value: $From) -> $To {
                intrinsics::rounding_cast(value)
            }
        }
    )*};
}

to_float!(specs::Numbers::F64::Plain::IsOfUnsigned, f32 specs::Numbers::F64::Methods::binary32: u8 u16);
to_float!(specs::Numbers::F64::Plain::IsOfUnsigned, f64 specs::Numbers::F64::Methods::binary64: u8 u16 u32);
to_float!(specs::Numbers::F64::Plain::IsOfSigned, f32 specs::Numbers::F64::Methods::binary32: i8 i16);
to_float!(specs::Numbers::F64::Plain::IsOfSigned, f64 specs::Numbers::F64::Methods::binary64: i8 i16 i32);

impl From<f32> for f64 {
    ghost from_gives = { specs.float_operators.IsRounded specs.floats.binary64 };

    #[inline]
    fn from(value: f32) -> f64 {
        intrinsics::choose_bits(intrinsics::rounding_cast::<f32, MaybeNan<f64>>(value))
    }
}

macro_rules! from_bool {
    ($Gives:path, $($To:ident)*) => {$(
        impl From<bool> for $To {
            ghost from_gives = { $Gives };

            #[inline]
            fn from(value: bool) -> $To {
                value as $To
            }
        }
    )*};
}

from_bool!(specs::Numbers::Int::UnsignedBit, u8 u16 u32 u64 u128 usize);
from_bool!(specs::Numbers::Int::SignedBit, i8 i16 i32 i64 i128 isize);

impl From<bool> for f32 {
    ghost from_gives = { specs.plain_floats.IsOfBool specs.floats.binary32 };

    #[inline]
    fn from(value: bool) -> f32 {
        f32::from(value as u8)
    }
}

impl From<bool> for f64 {
    ghost from_gives = { specs.plain_floats.IsOfBool specs.floats.binary64 };

    #[inline]
    fn from(value: bool) -> f64 {
        f64::from(value as u8)
    }
}
