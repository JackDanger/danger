// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Between two types of integers that aren't 0.

use super::{Integer, NonZero};
use crate::num::overflow::Overflow;
use crate::num::{IntErrorKind, TryFromIntError};

/// It tests for 0 again, since a named impl of `TryFrom` may give that.
impl<T: Integer + Overflow, U: Integer + TryFrom<T, Error: Drop>> TryFrom<NonZero<T>> for NonZero<U> {
    type Error = TryFromIntError;

    ghost try_from_gives = {
        λ value result. elim result [
          | Ok it ↦ U-TryFrom.try_from_gives value (Ok it)
          | Err error ↦
              (U-TryFrom.try_from_gives value (Ok U-Integer.zero) × specs.overflow.IsZero error)
              ⊎ (((cause : _) × U-TryFrom.try_from_gives value (Err cause)) × T-Overflow.overflow_gives value error)
        ]
    };

    #[inline]
    fn try_from(value: NonZero<T>) -> Result<NonZero<U>, TryFromIntError> {
        let Ok(converted) = U::try_from(value.get()) else { return Err(T::overflow(value.get())) };
        NonZero::new(converted).ok_or(TryFromIntError(IntErrorKind::Zero))
    }
}

macro_rules! lossless {
    ($Gives:path, $From:ident => $($To:ident)*) => {$(
        impl From<NonZero<$From>> for NonZero<$To> {
            ghost from_gives = { $Gives };

            #[inline]
            fn from(value: NonZero<$From>) -> NonZero<$To> {
                unsafe { NonZero::new_unchecked($To::from(value.get())) }
            }
        }
    )*};
}

lossless!(specs::Numbers::Int::SameUnsigned, u8 => u16 u32 u64 u128 usize);
lossless!(specs::Numbers::Int::SameUnsigned, u16 => u32 u64 u128 usize);
lossless!(specs::Numbers::Int::SameUnsigned, u32 => u64 u128);
lossless!(specs::Numbers::Int::SameUnsigned, u64 => u128);
lossless!(specs::Numbers::Int::MadeSigned, u8 => i16 i32 i64 i128 isize);
lossless!(specs::Numbers::Int::MadeSigned, u16 => i32 i64 i128);
lossless!(specs::Numbers::Int::MadeSigned, u32 => i64 i128);
lossless!(specs::Numbers::Int::MadeSigned, u64 => i128);
lossless!(specs::Numbers::Int::SameSigned, i8 => i16 i32 i64 i128 isize);
lossless!(specs::Numbers::Int::SameSigned, i16 => i32 i64 i128 isize);
lossless!(specs::Numbers::Int::SameSigned, i32 => i64 i128);
lossless!(specs::Numbers::Int::SameSigned, i64 => i128);
