// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The union of bits with an integer that isn't 0, and the width.

use super::NonZero;
use crate::ops::{BitOr, BitOrAssign};

macro_rules! integers {
    ($Gives:path: $($T:ident $at:path),*) => {$(
        impl NonZero<$T> {
            pub const BITS: u32 = $T::BITS;
        }

        impl BitOr for NonZero<$T> {
            type Output = Self;

            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a b result };

            #[inline]
            fn bitor(self, other: Self) -> Self {
                unsafe { NonZero::new_unchecked(self.get() | other.get()) }
            }
        }

        impl BitOr<$T> for NonZero<$T> {
            type Output = Self;

            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a b result };

            #[inline]
            fn bitor(self, other: $T) -> Self {
                unsafe { NonZero::new_unchecked(BitOr::bitor(self.get(), other)) }
            }
        }

        impl BitOr<NonZero<$T>> for $T {
            type Output = NonZero<$T>;

            ghost gives = { λ a b result. $at usize_bits λ bits. $Gives bits a b result };

            #[inline]
            fn bitor(self, other: NonZero<$T>) -> NonZero<$T> {
                unsafe { NonZero::new_unchecked(BitOr::bitor(self, other.get())) }
            }
        }

        impl BitOrAssign for NonZero<$T> {
            ghost gives = { λ a b after. $at usize_bits λ bits. $Gives bits a b after };

            #[inline]
            fn bitor_assign(&mut self, other: Self) {
                *self = BitOr::bitor(*self, other.get());
            }
        }

        impl BitOrAssign<$T> for NonZero<$T> {
            ghost gives = { λ a b after. $at usize_bits λ bits. $Gives bits a b after };

            #[inline]
            fn bitor_assign(&mut self, other: $T) {
                *self = BitOr::bitor(*self, other);
            }
        }
    )*};
}

integers! {
    specs::Numbers::Wrappers::Unites:
    u8 specs::Numbers::Int::At8, u16 specs::Numbers::Int::At16, u32 specs::Numbers::Int::At32,
    u64 specs::Numbers::Int::At64, u128 specs::Numbers::Int::At128, usize specs::Numbers::Int::AtWord
}

integers! {
    specs::Numbers::Int::Operators::IsSignedOr:
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32,
    i64 specs::Numbers::Int::At64, i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}
