// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adding and subtracting an unsigned number.

use super::each_signed;
use crate::intrinsics::{self, truncating_cast};

macro_rules! mixed {
    ($($T:ident, $Unsigned:ident, $at:path, $least:literal, $width:expr, $most:expr;)*) => {$(
        impl $T {
            #[inline]
            pub const fn wrapping_add_unsigned(self, other: $Unsigned) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.wrapped bits (self +ℤ pos other) }
            {
                intrinsics::wrapping_add(self, truncating_cast(other))
            }

            #[inline]
            pub const fn overflowing_add_unsigned(self, other: $Unsigned) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ specs.int.wrapped bits (self +ℤ pos other) }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.FalseIf result.1 (specs.int.Fits bits (self +ℤ pos other))
                }
            {
                let wrapped = intrinsics::wrapping_add(self, truncating_cast(other));
                (wrapped, wrapped < self)
            }

            #[inline]
            pub const fn checked_add_unsigned(self, other: $Unsigned) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (specs.int.Fits bits (self +ℤ pos other)) (self +ℤ pos other)
                }
            {
                let wrapped = intrinsics::wrapping_add(self, truncating_cast(other));
                if wrapped < self { None } else { Some(wrapped) }
            }

            #[inline]
            pub const fn strict_add_unsigned(self, other: $Unsigned) -> $T
                ensures { result ≡ self +ℤ pos other }
                panics_only_if { $at usize_bits λ bits. ¬ specs.int.Fits bits (self +ℤ pos other) }
            {
                let Some(value) = self.checked_add_unsigned(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn saturating_add_unsigned(self, other: $Unsigned) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.saturated bits (self +ℤ pos other) }
            {
                let wrapped = intrinsics::wrapping_add(self, truncating_cast(other));
                if wrapped < self { $most } else { wrapped }
            }

            #[inline]
            pub const fn wrapping_sub_unsigned(self, other: $Unsigned) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.wrapped bits (self -ℤ pos other) }
            {
                intrinsics::wrapping_sub(self, truncating_cast(other))
            }

            #[inline]
            pub const fn overflowing_sub_unsigned(self, other: $Unsigned) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ specs.int.wrapped bits (self -ℤ pos other) }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.FalseIf result.1 (specs.int.Fits bits (self -ℤ pos other))
                }
            {
                (self.wrapping_sub_unsigned(other), matches!(self.checked_sub_unsigned(other), None))
            }

            #[inline]
            pub const fn checked_sub_unsigned(self, other: $Unsigned) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (specs.int.Fits bits (self -ℤ pos other)) (self -ℤ pos other)
                }
            {
                let wrapped = intrinsics::wrapping_sub(self, truncating_cast(other));
                if wrapped > self { None } else { Some(wrapped) }
            }

            #[inline]
            pub const fn strict_sub_unsigned(self, other: $Unsigned) -> $T
                ensures { result ≡ self -ℤ pos other }
                panics_only_if { $at usize_bits λ bits. ¬ specs.int.Fits bits (self -ℤ pos other) }
            {
                let Some(value) = self.checked_sub_unsigned(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn saturating_sub_unsigned(self, other: $Unsigned) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.saturated bits (self -ℤ pos other) }
            {
                let least = -1 - $most;
                if other > self.abs_diff(least) {
                    return least;
                }
                intrinsics::wrapping_sub(self, truncating_cast(other))
            }
        }
    )*};
}

each_signed!(mixed);
