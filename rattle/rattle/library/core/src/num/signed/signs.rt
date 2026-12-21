// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Signs, sizes and negation.

use super::each_signed;
use crate::intrinsics::{self, truncating_cast};
use crate::num::long::unless_long;

macro_rules! signs {
    ($($T:ident, $Unsigned:ident, $at:path, $least:literal, $width:expr, $most:expr;)*) => {$(
        impl $T {
            #[inline]
            pub const fn cast_unsigned(self) -> $Unsigned
                ensures { $at usize_bits λ bits. result ≡ specs.int.unsigned bits self }
            {
                truncating_cast(self)
            }

            #[inline]
            pub const fn signum(self) -> $T
                ensures { result ≡ specs.int.signum self }
            {
                if self < 0 { -1 } else if self == 0 { 0 } else { 1 }
            }

            #[inline]
            pub const fn is_positive(self) -> bool
                ensures { result ≡ specs.int.is_below (pos 0) self }
            {
                self > 0
            }

            #[inline]
            pub const fn is_negative(self) -> bool
                ensures { result ≡ specs.int.is_below self (pos 0) }
            {
                self < 0
            }

            // ---- Sizes

            #[inline]
            pub const fn unsigned_abs(self) -> $Unsigned
                ensures { result ≡ specs.int.magnitude self }
            {
                unless_long!($T, truncating_cast(intrinsics::wrapping_abs(self)), {
                    if self < 0 { (-1 - self) as $Unsigned + 1 } else { self as $Unsigned }
                })
            }

            #[inline]
            pub const fn abs_diff(self, other: $T) -> $Unsigned
                ensures { result ≡ specs.int.magnitude (self -ℤ other) }
            {
                let (least, greatest) = if self < other { (self, other) } else { (other, self) };
                truncating_cast(intrinsics::wrapping_sub(greatest, least))
            }

            #[inline]
            pub const fn abs(self) -> $T
                ensures { result ≡ pos (specs.int.magnitude self) }
                panics_only_if { $at usize_bits λ bits. self ≡ specs.int.least bits }
            {
                let Some(size) = self.checked_abs() else { crate::panicking::abort("attempt to negate with overflow") };
                size
            }

            #[inline]
            pub const fn wrapping_abs(self) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.wrapped bits (pos (specs.int.magnitude self)) }
            {
                unless_long!($T, intrinsics::wrapping_abs(self), {
                    truncating_cast(self.unsigned_abs())
                })
            }

            #[inline]
            pub const fn overflowing_abs(self) -> ($T, bool)
                ensures value {
                    $at usize_bits λ bits. result.0 ≡ specs.int.wrapped bits (pos (specs.int.magnitude self))
                }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.TrueIf result.1 (self ≡ specs.int.least bits)
                }
                ensures fits {
                    result.1 ≡ false → $at usize_bits λ bits. specs.int.Fits bits (specs.int.negated self)
                }
            {
                (self.wrapping_abs(), self < -$most)
            }

            #[inline]
            pub const fn checked_abs(self) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result
                      (¬ (self ≡ specs.int.least bits))
                      (pos (specs.int.magnitude self))
                }
            {
                let size = unless_long!($T, intrinsics::wrapping_abs(self), self.wrapping_abs());
                if self < -$most { None } else { Some(size) }
            }

            #[inline]
            pub const fn strict_abs(self) -> $T
                ensures { result ≡ pos (specs.int.magnitude self) }
                panics_only_if { $at usize_bits λ bits. self ≡ specs.int.least bits }
            {
                self.abs()
            }

            #[inline]
            pub const fn saturating_abs(self) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.saturated bits (pos (specs.int.magnitude self)) }
            {
                if self < 0 { self.saturating_neg() } else { self }
            }

            // ---- Negation

            #[inline]
            pub const fn wrapping_neg(self) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.wrapped bits (specs.int.negated self) }
            {
                intrinsics::wrapping_sub(0, self)
            }

            #[inline]
            pub const fn overflowing_neg(self) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ specs.int.wrapped bits (specs.int.negated self) }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.TrueIf result.1 (self ≡ specs.int.least bits)
                }
                ensures fits {
                    result.1 ≡ false → $at usize_bits λ bits. specs.int.Fits bits (specs.int.negated self)
                }
            {
                (self.wrapping_neg(), self < -$most)
            }

            #[inline]
            pub const fn checked_neg(self) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (¬ (self ≡ specs.int.least bits)) (specs.int.negated self)
                }
            {
                if self >= -$most { Some(-self) } else { None }
            }

            #[inline]
            pub const fn strict_neg(self) -> $T
                ensures { result ≡ specs.int.negated self }
                panics_only_if { $at usize_bits λ bits. self ≡ specs.int.least bits }
            {
                let Some(value) = self.checked_neg() else { crate::panicking::abort("a strict operation overflowed") };
                value
            }

            #[inline]
            pub const fn saturating_neg(self) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.saturated bits (specs.int.negated self) }
            {
                if self < -$most { $most } else { -self }
            }
        }
    )*};
}

each_signed!(signs);
