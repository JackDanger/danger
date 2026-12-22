// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shifts that take any amount. An overflow is an amount out of range, and not a lost bit.

use super::each_signed;
use crate::intrinsics;

macro_rules! shifts {
    ($($T:ident, $Unsigned:ident, $at:path, $least:literal, $width:expr, $most:expr;)*) => {$(
        impl $T {
            // ---- Left

            #[inline]
            pub const fn wrapping_shl(self, amount: u32) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.shifted_left bits self (amount % bits) }
            {
                intrinsics::wrapping_shl(self, amount)
            }

            #[inline]
            pub const fn overflowing_shl(self, amount: u32) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ specs.int.shifted_left bits self (amount % bits) }
                ensures overflow { $at usize_bits λ bits. result.1 ≡ leb bits amount }
            {
                (self.wrapping_shl(amount), amount >= $width)
            }

            #[inline]
            pub const fn checked_shl(self, amount: u32) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (amount < bits) (specs.int.shifted_left bits self amount)
                }
            {
                if amount < $width { Some(self << amount) } else { None }
            }

            #[inline]
            pub const fn strict_shl(self, amount: u32) -> $T
                ensures value { $at usize_bits λ bits. result ≡ specs.int.shifted_left bits self amount }
                ensures in_range { $at usize_bits λ bits. amount < bits }
                panics_only_if { $at usize_bits λ bits. bits ≤ amount }
            {
                let Some(value) = self.checked_shl(amount) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn unbounded_shl(self, amount: u32) -> $T
                ensures {
                    $at usize_bits λ bits. result ≡ cond (ltb amount bits) (specs.int.shifted_left bits self amount) (pos 0)
                }
            {
                if amount < $width { self << amount } else { 0 }
            }

            // ---- Right

            #[inline]
            pub const fn wrapping_shr(self, amount: u32) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.shifted_right self (amount % bits) }
            {
                intrinsics::wrapping_shr(self, amount)
            }

            #[inline]
            pub const fn overflowing_shr(self, amount: u32) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ specs.int.shifted_right self (amount % bits) }
                ensures overflow { $at usize_bits λ bits. result.1 ≡ leb bits amount }
            {
                (self.wrapping_shr(amount), amount >= $width)
            }

            #[inline]
            pub const fn checked_shr(self, amount: u32) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (amount < bits) (specs.int.shifted_right self amount)
                }
            {
                if amount < $width { Some(self >> amount) } else { None }
            }

            #[inline]
            pub const fn strict_shr(self, amount: u32) -> $T
                ensures value { result ≡ specs.int.shifted_right self amount }
                ensures in_range { $at usize_bits λ bits. amount < bits }
                panics_only_if { $at usize_bits λ bits. bits ≤ amount }
            {
                let Some(value) = self.checked_shr(amount) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn unbounded_shr(self, amount: u32) -> $T
                ensures { result ≡ specs.int.shifted_right self amount }
            {
                let bits: u32 = $width;
                self >> if amount < bits { amount } else { bits - 1 }
            }
        }
    )*};
}

each_signed!(shifts);
