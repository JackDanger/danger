// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators' traits and the casts of `MaybeNan`. None has a precondition.

use crate::intrinsics::{choose_bits, rounding_cast, saturating_cast};
use crate::num::MaybeNan;
use crate::num::casts::FloatCast;
use crate::ops::{
    Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Rem, RemAssign, Sub, SubAssign,
};

// ---- Operators

macro_rules! operator {
    ($Trait:ident $method:ident, $Assign:ident $assign:ident, $operator:tt, $Gives:path) => {
        operator!(f32 specs::Numbers::F64::Methods::binary32, $Trait $method, $Assign $assign, $operator, $Gives);
        operator!(f64 specs::Numbers::F64::Methods::binary64, $Trait $method, $Assign $assign, $operator, $Gives);
    };
    ($T:ident $format:path, $Trait:ident $method:ident, $Assign:ident $assign:ident, $operator:tt, $Gives:path) => {
        impl $Trait for MaybeNan<$T> {
            type Output = MaybeNan<$T>;

            ghost gives = { $Gives $format };

            #[inline]
            const fn $method(self, other: Self) -> Self {
                self $operator other
            }
        }

        impl $Assign for MaybeNan<$T> {
            ghost gives = { $Gives $format };

            #[inline]
            fn $assign(&mut self, other: Self) {
                *self = *self $operator other;
            }
        }
    };
}

operator!(Add add, AddAssign add_assign, +, specs::Numbers::F64::OrNan::IsSum);
operator!(Sub sub, SubAssign sub_assign, -, specs::Numbers::F64::OrNan::IsDifference);
operator!(Mul mul, MulAssign mul_assign, *, specs::Numbers::F64::OrNan::IsProduct);
operator!(Div div, DivAssign div_assign, /, specs::Numbers::F64::OrNan::IsQuotient);
operator!(Rem rem, RemAssign rem_assign, %, specs::Numbers::F64::OrNan::IsRemainder);

macro_rules! of_one_format {
    ($($T:ident),*) => {$(
        impl Neg for MaybeNan<$T> {
            type Output = MaybeNan<$T>;

            ghost gives = { specs.or_nan.IsNegation };

            #[inline]
            const fn neg(self) -> Self {
                -self
            }
        }

        impl From<$T> for MaybeNan<$T> {
            ghost from_gives = { λ value result. result ≡ specs.f64.forget_nan_bits value };

            #[inline]
            fn from(value: $T) -> Self {
                value.or_nan()
            }
        }
    )*};
}

of_one_format!(f32, f64);

// ---- Between the formats

impl From<MaybeNan<f32>> for MaybeNan<f64> {
    ghost from_gives = { specs.or_nan.IsRounded specs.floats.binary64 };

    #[inline]
    fn from(value: MaybeNan<f32>) -> Self {
        rounding_cast(value)
    }
}

impl FloatCast<MaybeNan<f64>> for MaybeNan<f32> {
    ghost cast_gives = { specs.or_nan.IsRounded specs.floats.binary64 };

    #[inline]
    const fn cast(self) -> MaybeNan<f64> {
        rounding_cast(self)
    }
}

impl FloatCast<MaybeNan<f32>> for MaybeNan<f64> {
    ghost cast_gives = { specs.or_nan.IsRounded specs.floats.binary32 };

    #[inline]
    const fn cast(self) -> MaybeNan<f32> {
        rounding_cast(self)
    }
}

// ---- From an integer, to the nearest float

macro_rules! from_integers {
    ($Gives:path: $($Int:ident)*) => {$(
        from_integers!($Int => f32 specs::Numbers::F64::Methods::binary32, $Gives);
        from_integers!($Int => f64 specs::Numbers::F64::Methods::binary64, $Gives);
    )*};
    ($Int:ident => $T:ident $format:path, $Gives:path) => {
        impl FloatCast<MaybeNan<$T>> for $Int {
            ghost cast_gives = { $Gives $format };

            #[inline]
            const fn cast(self) -> MaybeNan<$T> {
                rounding_cast(self)
            }
        }
    };
}

from_integers!(specs::Numbers::F64::Plain::IsOfUnsigned: u8 u16 u32 u64 u128 usize);
from_integers!(specs::Numbers::F64::Plain::IsOfSigned: i8 i16 i32 i64 i128 isize);

// ---- To an integer. These drop the fraction, and stop at the ends of the range. The NaN gives 0.

macro_rules! to_integers {
    ($value_of:path: $($Int:ident $At:path),*) => {$(
        to_integers!(f32 => $Int, $At, $value_of);
        to_integers!(f64 => $Int, $At, $value_of);
    )*};
    ($T:ident => $Int:ident, $At:path, $value_of:path) => {
        impl FloatCast<$Int> for MaybeNan<$T> {
            ghost cast_gives = { λ value result. $At usize_bits λ bits. result ≡ $value_of bits value };

            #[inline]
            const fn cast(self) -> $Int {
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

macro_rules! to_wide_integers {
    ($($T:ident => $Int:ident $value_of:path),*) => {$(
        impl FloatCast<$Int> for MaybeNan<$T> {
            ghost cast_gives = { λ value result. result ≡ $value_of 128 value };

            #[inline]
            const fn cast(self) -> $Int {
                FloatCast::cast(choose_bits::<_, $T>(self))
            }
        }
    )*};
}

to_wide_integers! {
    f32 => u128 specs::Numbers::Int::Conversions::float_as_unsigned,
    f64 => u128 specs::Numbers::Int::Conversions::float_as_unsigned,
    f32 => i128 specs::Numbers::Int::Conversions::float_as_signed,
    f64 => i128 specs::Numbers::Int::Conversions::float_as_signed
}
