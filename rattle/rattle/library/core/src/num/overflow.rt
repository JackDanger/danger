// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why an integer doesn't fit another type.

use crate::num::{IntErrorKind, TryFromIntError};

/// The integer types. Nothing outside `core` can name it.
pub trait Overflow {
    ghost overflow_gives: { Self → types.num-TryFromIntError → Type 0 };

    /// The error if the value doesn't fit.
    fn overflow(value: Self) -> TryFromIntError
        ensures { overflow_gives value result };
}

macro_rules! overflow {
    ($Gives:path: $($T:ident)*, |$value:ident| $kind:expr) => {$(
        impl Overflow for $T {
            ghost overflow_gives = { $Gives };

            #[inline]
            fn overflow($value: $T) -> TryFromIntError {
                TryFromIntError($kind)
            }
        }
    )*};
}

overflow!(specs::Numbers::Overflow::OfUnsigned: u8 u16 u32 u64 u128 usize, |value| IntErrorKind::PosOverflow);
overflow!(
    specs::Numbers::Overflow::OfSigned: i8 i16 i32 i64 i128 isize,
    |value| if value < 0 { IntErrorKind::NegOverflow } else { IntErrorKind::PosOverflow }
);
