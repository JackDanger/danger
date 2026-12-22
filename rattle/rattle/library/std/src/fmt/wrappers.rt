// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A wrapped integer is shown as the integer is.

use core::num::{NonZero, Saturating, Wrapping};
use crate::fmt::{Binary, Debug, Display, Formatter, LowerHex, Octal, Result, UpperHex};

macro_rules! non_zero {
    ($Trait:ident: $($T:ident)*) => {$(
        impl $Trait for NonZero<$T> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                <$T as $Trait>::fmt(&self.get(), f)
            }
        }
    )*};
}

macro_rules! shown_as_integer {
    ($($Trait:ident)*) => {$(
        non_zero!($Trait: u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

        impl<T: $Trait> $Trait for Wrapping<T> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                T::fmt(&self.0, f)
            }
        }

        impl<T: $Trait> $Trait for Saturating<T> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                T::fmt(&self.0, f)
            }
        }
    )*};
}

shown_as_integer!(Display Debug Binary Octal LowerHex UpperHex);
