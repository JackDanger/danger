// Modified by Anthropic, 2026-12-14

//! Adding and subtracting a signed number.

use super::each_unsigned;
use crate::intrinsics::{truncating_cast, wrapping_add, wrapping_sub};

macro_rules! mixed {
    ($($T:ident, $Signed:ident, $at:path, $least:literal, $width:expr, $half:expr;)*) => {$(
        impl $T {
            #[inline]
            pub const fn cast_signed(self) -> $Signed
                ensures { $at usize_bits λ bits. result ≡ specs.int.signed bits self }
            {
                truncating_cast(self)
            }

            #[inline]
            pub const fn wrapping_add_signed(self, other: $Signed) -> $T
                ensures { $at usize_bits λ bits. result ≡ (self + specs.int.unsigned bits other) % 2 ^ bits }
            {
                wrapping_add(self, truncating_cast(other))
            }

            #[inline]
            pub const fn overflowing_add_signed(self, other: $Signed) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ (self + specs.int.unsigned bits other) % 2 ^ bits }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.FalseIf result.1 (specs.unsigned.Fits (2 ^ bits) (pos self +ℤ other))
                }
            {
                let wrapped = wrapping_add(self, truncating_cast(other));
                (wrapped, (wrapped < self) != (other < 0))
            }

            #[inline]
            pub const fn checked_add_signed(self, other: $Signed) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result
                      (specs.unsigned.Fits (2 ^ bits) (pos self +ℤ other))
                      (specs.int.magnitude (pos self +ℤ other))
                }
            {
                let wrapped = wrapping_add(self, truncating_cast(other));
                if (wrapped < self) != (other < 0) { None } else { Some(wrapped) }
            }

            #[inline]
            pub const fn strict_add_signed(self, other: $Signed) -> $T
                ensures { result ≡ specs.int.magnitude (pos self +ℤ other) }
                panics_only_if { $at usize_bits λ bits. ¬ specs.unsigned.Fits (2 ^ bits) (pos self +ℤ other) }
            {
                let Some(value) = self.checked_add_signed(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn saturating_add_signed(self, other: $Signed) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.unsigned.saturated (2 ^ bits) (pos self +ℤ other) }
            {
                let wrapped = wrapping_add(self, truncating_cast(other));
                if (wrapped < self) == (other < 0) {
                    wrapped
                } else if other < 0 {
                    0
                } else {
                    !0
                }
            }

            #[inline]
            pub const fn wrapping_sub_signed(self, other: $Signed) -> $T
                ensures { $at usize_bits λ bits. result ≡ (self + 2 ^ bits - specs.int.unsigned bits other) % 2 ^ bits }
            {
                wrapping_sub(self, truncating_cast(other))
            }

            #[inline]
            pub const fn overflowing_sub_signed(self, other: $Signed) -> ($T, bool)
                ensures value {
                    $at usize_bits λ bits. result.0 ≡ (self + 2 ^ bits - specs.int.unsigned bits other) % 2 ^ bits
                }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.FalseIf result.1 (specs.unsigned.Fits (2 ^ bits) (pos self -ℤ other))
                }
            {
                let wrapped = wrapping_sub(self, truncating_cast(other));
                (wrapped, (wrapped < self) != (other > 0))
            }

            #[inline]
            pub const fn checked_sub_signed(self, other: $Signed) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result
                      (specs.unsigned.Fits (2 ^ bits) (pos self -ℤ other))
                      (specs.int.magnitude (pos self -ℤ other))
                }
            {
                let wrapped = wrapping_sub(self, truncating_cast(other));
                if (wrapped < self) != (other > 0) { None } else { Some(wrapped) }
            }

            #[inline]
            pub const fn checked_signed_diff(self, other: $T) -> Option<$Signed>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (specs.int.Fits bits (pos self -ℤ pos other))
                      (pos self -ℤ pos other)
                }
            {
                let wrapped: $Signed = truncating_cast(wrapping_sub(self, other));
                if (self >= other) == (wrapped < 0) { None } else { Some(wrapped) }
            }

            #[inline]
            pub const fn strict_sub_signed(self, other: $Signed) -> $T
                ensures { result ≡ specs.int.magnitude (pos self -ℤ other) }
                panics_only_if { $at usize_bits λ bits. ¬ specs.unsigned.Fits (2 ^ bits) (pos self -ℤ other) }
            {
                let Some(value) = self.checked_sub_signed(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn saturating_sub_signed(self, other: $Signed) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.unsigned.saturated (2 ^ bits) (pos self -ℤ other) }
            {
                let wrapped = wrapping_sub(self, truncating_cast(other));
                if (wrapped < self) == (other > 0) {
                    wrapped
                } else if other > 0 {
                    0
                } else {
                    !0
                }
            }
        }
    )*};
}

each_unsigned!(mixed);
