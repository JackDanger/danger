// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shifts that take any amount. An overflow is an amount out of range, and not a lost bit.

use super::each_unsigned;
use crate::intrinsics;

macro_rules! shifts {
    ($($T:ident, $Signed:ident, $at:path, $least:literal, $width:expr, $half:expr;)*) => {$(
        impl $T {
            // ---- Left

            #[inline]
            pub const fn wrapping_shl(self, amount: u32) -> $T
                ensures { $at usize_bits λ bits. result ≡ (self * 2 ^ (amount % bits)) % 2 ^ bits }
            {
                intrinsics::wrapping_shl(self, amount)
            }

            #[inline]
            pub const fn overflowing_shl(self, amount: u32) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ (self * 2 ^ (amount % bits)) % 2 ^ bits }
                ensures overflow { $at usize_bits λ bits. result.1 ≡ leb bits amount }
            {
                let bits: u32 = $width;
                (self << (amount % bits), amount >= bits)
            }

            #[inline]
            pub const fn checked_shl(self, amount: u32) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (amount < bits) ((self * 2 ^ amount) % 2 ^ bits)
                }
            {
                let bits: u32 = $width;
                if amount < bits { Some(self << amount) } else { None }
            }

            #[inline]
            pub const fn strict_shl(self, amount: u32) -> $T
                ensures value { $at usize_bits λ bits. result ≡ (self * 2 ^ amount) % 2 ^ bits }
                ensures in_range { $at usize_bits λ bits. amount < bits }
                panics_only_if { $at usize_bits λ bits. bits ≤ amount }
            {
                let bits: u32 = $width;
                if amount >= bits {
                    crate::panicking::abort("a strict operation overflowed");
                }
                self << amount
            }

            #[inline]
            pub const fn unbounded_shl(self, amount: u32) -> $T
                ensures { $at usize_bits λ bits. result ≡ (self * 2 ^ amount) % 2 ^ bits }
            {
                let bits: u32 = $width;
                if amount < bits { self << amount } else { 0 }
            }

            // ---- Right

            #[inline]
            pub const fn wrapping_shr(self, amount: u32) -> $T
                ensures { $at usize_bits λ bits. result ≡ self / 2 ^ (amount % bits) }
            {
                intrinsics::wrapping_shr(self, amount)
            }

            #[inline]
            pub const fn overflowing_shr(self, amount: u32) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ self / 2 ^ (amount % bits) }
                ensures overflow { $at usize_bits λ bits. result.1 ≡ leb bits amount }
            {
                let bits: u32 = $width;
                (self >> (amount % bits), amount >= bits)
            }

            #[inline]
            pub const fn checked_shr(self, amount: u32) -> Option<$T>
                ensures { $at usize_bits λ bits. specs.int.SomeIf result (amount < bits) (self / 2 ^ amount) }
            {
                let bits: u32 = $width;
                if amount < bits { Some(self >> amount) } else { None }
            }

            #[inline]
            pub const fn strict_shr(self, amount: u32) -> $T
                ensures value { result ≡ self / 2 ^ amount }
                ensures in_range { $at usize_bits λ bits. amount < bits }
                panics_only_if { $at usize_bits λ bits. bits ≤ amount }
            {
                let bits: u32 = $width;
                if amount >= bits {
                    crate::panicking::abort("a strict operation overflowed");
                }
                self >> amount
            }

            #[inline]
            pub const fn unbounded_shr(self, amount: u32) -> $T
                ensures { result ≡ self / 2 ^ amount }
            {
                let bits: u32 = $width;
                if amount < bits { self >> amount } else { 0 }
            }
        }
    )*};
}

each_unsigned!(shifts);
