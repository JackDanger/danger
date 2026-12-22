// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adding, subtracting, multiplying and negating.

use super::each_unsigned;
use crate::intrinsics;
use crate::num::long::{overflowing_mul, unless_long};

macro_rules! arithmetic {
    ($($T:ident, $Signed:ident, $at:path, $least:literal, $width:expr, $half:expr;)*) => {$(
        impl $T {
            // ---- Wrapping around. The clauses after `value` hold whichever width a word has.

            #[inline]
            pub const fn wrapping_add(self, other: $T) -> $T
                ensures value { $at usize_bits λ bits. result ≡ (self + other) % 2 ^ bits }
                ensures low_bits { result % 2 ^ $least ≡ (self + other) % 2 ^ $least }
                ensures exact { self ≤ result → result ≡ self + other }
                ensures at_most { result ≤ self + other }
            {
                intrinsics::wrapping_add(self, other)
            }

            #[inline]
            pub const fn wrapping_sub(self, other: $T) -> $T
                ensures value { $at usize_bits λ bits. result ≡ (self + 2 ^ bits - other) % 2 ^ bits }
                ensures low_bits { (result + other) % 2 ^ $least ≡ self % 2 ^ $least }
                ensures exact { other ≤ self → result ≡ self - other }
                ensures wraps { self < other → self < result }
            {
                intrinsics::wrapping_sub(self, other)
            }

            #[inline]
            pub const fn wrapping_mul(self, other: $T) -> $T
                ensures value { $at usize_bits λ bits. result ≡ (self * other) % 2 ^ bits }
                ensures low_bits { result % 2 ^ $least ≡ (self * other) % 2 ^ $least }
            {
                intrinsics::wrapping_mul(self, other)
            }

            #[inline]
            pub const fn wrapping_neg(self) -> $T
                ensures { $at usize_bits λ bits. result ≡ (2 ^ bits - self) % 2 ^ bits }
            {
                intrinsics::wrapping_sub(0, self)
            }

            #[inline]
            pub const fn overflowing_add(self, other: $T) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ (self + other) % 2 ^ bits }
                ensures overflow { $at usize_bits λ bits. result.1 ≡ leb (2 ^ bits) (self + other) }
            {
                unless_long!(
                    $T,
                    (intrinsics::wrapping_add(self, other), other > !self),
                    intrinsics::overflowing_add(self, other)
                )
            }

            #[inline]
            pub const fn overflowing_sub(self, other: $T) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ (self + 2 ^ bits - other) % 2 ^ bits }
                ensures overflow { result.1 ≡ ltb self other }
            {
                (intrinsics::wrapping_sub(self, other), self < other)
            }

            #[inline]
            pub const fn overflowing_mul(self, other: $T) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ (self * other) % 2 ^ bits }
                ensures overflow { $at usize_bits λ bits. result.1 ≡ leb (2 ^ bits) (self * other) }
            {
                overflowing_mul!($T, self, other)
            }

            #[inline]
            pub const fn overflowing_neg(self) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ (2 ^ bits - self) % 2 ^ bits }
                ensures overflow { result.1 ≡ ltb 0 self }
            {
                (intrinsics::wrapping_sub(0, self), self > 0)
            }

            // ---- Checking for overflow

            #[inline]
            pub const fn checked_add(self, other: $T) -> Option<$T>
                ensures { $at usize_bits λ bits. specs.int.SomeIf result (self + other < 2 ^ bits) (self + other) }
            {
                if other > !self { None } else { Some(self + other) }
            }

            #[inline]
            pub const fn checked_sub(self, other: $T) -> Option<$T>
                ensures { specs.int.SomeIf result (other ≤ self) (self - other) }
            {
                if self < other { None } else { Some(self - other) }
            }

            #[inline]
            pub const fn checked_mul(self, other: $T) -> Option<$T>
                ensures { $at usize_bits λ bits. specs.int.SomeIf result (self * other < 2 ^ bits) (self * other) }
            {
                let (product, overflows) = overflowing_mul!($T, self, other);
                if overflows { None } else { Some(product) }
            }

            #[inline]
            pub const fn checked_neg(self) -> Option<$T>
                ensures { specs.int.SomeIf result (self ≡ 0) 0 }
            {
                if self == 0 { Some(0) } else { None }
            }

            #[inline]
            pub const fn strict_add(self, other: $T) -> $T
                ensures { result ≡ self + other }
                panics_only_if { $at usize_bits λ bits. 2 ^ bits ≤ self + other }
            {
                let Some(value) = self.checked_add(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn strict_sub(self, other: $T) -> $T
                ensures { result + other ≡ self }
                panics_only_if { self < other }
            {
                let Some(value) = self.checked_sub(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn strict_mul(self, other: $T) -> $T
                ensures { result ≡ self * other }
                panics_only_if { $at usize_bits λ bits. 2 ^ bits ≤ self * other }
            {
                let Some(value) = self.checked_mul(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn strict_neg(self) -> $T
                ensures { (result ≡ 0) × (self ≡ 0) }
                panics_only_if { 0 < self }
            {
                let Some(value) = self.checked_neg() else { crate::panicking::abort("a strict operation overflowed") };
                value
            }

            // ---- Stopping at the ends of the range

            #[inline]
            pub const fn saturating_add(self, other: $T) -> $T
                ensures value { $at usize_bits λ bits. result ≡ min (self + other) (2 ^ bits - 1) }
                ensures bounds { self ≤ result × other ≤ result × result ≤ self + other }
                spec { λ run. limited_to (λ _ _ _. no_effects) this-clauses run }
            {
                unless_long!($T, intrinsics::saturating_add(self, other), {
                    if other > !self { !0 } else { self + other }
                })
            }

            /// In a clause, `-` stops at 0 too.
            #[inline]
            pub const fn saturating_sub(self, other: $T) -> $T
                ensures { result ≡ self - other }
            {
                unless_long!($T, intrinsics::saturating_sub(self, other), {
                    if self < other { 0 } else { self - other }
                })
            }

            #[inline]
            pub const fn saturating_mul(self, other: $T) -> $T
                ensures { $at usize_bits λ bits. result ≡ min (self * other) (2 ^ bits - 1) }
            {
                unless_long!($T, intrinsics::saturating_mul(self, other), {
                    let (product, overflows) = overflowing_mul!($T, self, other);
                    if overflows { !0 } else { product }
                })
            }

            // ---- Distances

            #[inline]
            pub const fn abs_diff(self, other: $T) -> $T
                ensures { result ≡ (self - other) + (other - self) }
            {
                if self < other { other - self } else { self - other }
            }

            #[inline]
            pub const fn midpoint(self, other: $T) -> $T
                ensures { result ≡ (self + other) / 2 }
            {
                if self < other { self + ((other - self) >> 1) } else { other + ((self - other) >> 1) }
            }

            // ---- Helpers

            /// It takes the greatest result, so that its clause names no width.
            #[inline]
            pub(crate) const fn product_up_to(self, other: $T, most: $T) -> Option<$T>
                ensures { specs.int.SomeIf result (self * other ≤ most) (self * other) }
            {
                let (product, overflows) = overflowing_mul!($T, self, other);
                if overflows || product > most { None } else { Some(product) }
            }
        }
    )*};
}

each_unsigned!(arithmetic);
