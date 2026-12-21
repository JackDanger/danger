// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts that have no precondition. The dialect's `as` from a float calls them.

use crate::intrinsics::{choose_bits, rounding_cast, saturating_cast, truncating_cast};
use crate::num::MaybeNan;

#[lang = "float_cast"]
pub trait FloatCast<To> {
    ghost cast_gives: { Self → To → Type 0 } = { λ _ _. ⊤ };

    const fn cast(self) -> To
        ensures { cast_gives self result };
}

impl FloatCast<f32> for f32 {
    ghost cast_gives = { λ value result. result ≡ value };

    #[inline]
    const fn cast(self) -> f32 {
        self
    }
}

impl FloatCast<f64> for f32 {
    ghost cast_gives = { specs.float_operators.IsRounded specs.floats.binary64 };

    #[inline]
    const fn cast(self) -> f64 {
        choose_bits(rounding_cast::<_, MaybeNan<f64>>(self))
    }
}

impl FloatCast<f32> for f64 {
    ghost cast_gives = { specs.float_operators.IsRounded specs.floats.binary32 };

    #[inline]
    const fn cast(self) -> f32 {
        choose_bits(rounding_cast::<_, MaybeNan<f32>>(self))
    }
}

impl FloatCast<f64> for f64 {
    ghost cast_gives = { λ value result. result ≡ value };

    #[inline]
    const fn cast(self) -> f64 {
        self
    }
}

macro_rules! to_integers {
    ($value_of:path: $($T:ident $At:path),*) => {$(
        to_integers!(f32 => $T, $At, $value_of);
        to_integers!(f64 => $T, $At, $value_of);
    )*};
    ($Float:ident => $T:ident, $At:path, $value_of:path) => {
        impl FloatCast<$T> for $Float {
            ghost cast_gives = { λ value result. $At usize_bits λ bits. result ≡ $value_of bits value };

            #[inline]
            const fn cast(self) -> $T {
                saturating_cast(self)
            }
        }
    };
}

to_integers! {
    specs::Numbers::Int::Conversions::float_as_unsigned:
    u8 specs::Numbers::Int::At8,
    u16 specs::Numbers::Int::At16,
    u32 specs::Numbers::Int::At32,
    u64 specs::Numbers::Int::At64,
    usize specs::Numbers::Int::AtWord
}
to_integers! {
    specs::Numbers::Int::Conversions::float_as_signed:
    i8 specs::Numbers::Int::At8,
    i16 specs::Numbers::Int::At16,
    i32 specs::Numbers::Int::At32,
    i64 specs::Numbers::Int::At64,
    isize specs::Numbers::Int::AtWord
}

// ---- 128 bits, from the float's own bits, since O3 declines MIR's cast to them

const fn to_u128(x: f64) -> u128
    ensures { result ≡ specs.conversions.float_as_unsigned 128 x }
{
    if !(x >= 18446744073709551616.0) {
        return truncating_cast(saturating_cast::<f64, u64>(x));
    }

    // The value is the 53 digits times 2^(exponent - 1075), and 2^128 has the exponent 1151.
    let bits = x.to_bits();
    let exponent = bits >> 52;
    if exponent >= 1151 {
        return !0;
    }
    truncating_cast::<u64, u128>(bits % (1 << 52) + (1 << 52)) << (exponent - 1075)
}

const fn to_i128(x: f64) -> i128
    ensures { result ≡ specs.conversions.float_as_signed 128 x }
{
    let size = to_u128(x.abs());
    if size >> 127 != 0 {
        return if x < 0.0 { i128::MIN } else { i128::MAX };
    }
    let size: i128 = truncating_cast(size);
    if x < 0.0 { -size } else { size }
}

impl FloatCast<u128> for f64 {
    ghost cast_gives = { λ value result. result ≡ specs.conversions.float_as_unsigned 128 value };

    #[inline]
    const fn cast(self) -> u128 {
        to_u128(self)
    }
}

impl FloatCast<i128> for f64 {
    ghost cast_gives = { λ value result. result ≡ specs.conversions.float_as_signed 128 value };

    #[inline]
    const fn cast(self) -> i128 {
        to_i128(self)
    }
}

impl FloatCast<u128> for f32 {
    ghost cast_gives = { λ value result. result ≡ specs.conversions.float_as_unsigned 128 value };

    #[inline]
    const fn cast(self) -> u128 {
        to_u128(FloatCast::cast(self))
    }
}

impl FloatCast<i128> for f32 {
    ghost cast_gives = { λ value result. result ≡ specs.conversions.float_as_signed 128 value };

    #[inline]
    const fn cast(self) -> i128 {
        to_i128(FloatCast::cast(self))
    }
}
