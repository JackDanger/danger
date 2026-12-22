// Modified by Anthropic, 2026-12-14

//! Adding, subtracting and multiplying.

use super::each_signed;
use crate::intrinsics;
use crate::num::long::{overflowing_mul, unless_long};

macro_rules! arithmetic {
    ($($T:ident, $Unsigned:ident, $at:path, $least:literal, $width:expr, $most:expr;)*) => {$(
        impl $T {
            // ---- Wrapping around

            #[inline]
            pub const fn wrapping_add(self, other: $T) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.wrapped bits (self +ℤ other) }
            {
                intrinsics::wrapping_add(self, other)
            }

            #[inline]
            pub const fn wrapping_sub(self, other: $T) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.wrapped bits (self -ℤ other) }
            {
                intrinsics::wrapping_sub(self, other)
            }

            #[inline]
            pub const fn wrapping_mul(self, other: $T) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.wrapped bits (self *ℤ other) }
            {
                intrinsics::wrapping_mul(self, other)
            }

            #[inline]
            pub const fn overflowing_add(self, other: $T) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ specs.int.wrapped bits (self +ℤ other) }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.FalseIf result.1 (specs.int.Fits bits (self +ℤ other))
                }
            {
                unless_long!(
                    $T,
                    {
                        let wrapped = intrinsics::wrapping_add(self, other);
                        (wrapped, (wrapped < self) != (other < 0))
                    },
                    intrinsics::overflowing_add(self, other)
                )
            }

            #[inline]
            pub const fn overflowing_sub(self, other: $T) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ specs.int.wrapped bits (self -ℤ other) }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.FalseIf result.1 (specs.int.Fits bits (self -ℤ other))
                }
            {
                unless_long!(
                    $T,
                    {
                        let wrapped = intrinsics::wrapping_sub(self, other);
                        (wrapped, (wrapped > self) != (other < 0))
                    },
                    intrinsics::overflowing_sub(self, other)
                )
            }

            #[inline]
            pub const fn overflowing_mul(self, other: $T) -> ($T, bool)
                ensures value { $at usize_bits λ bits. result.0 ≡ specs.int.wrapped bits (self *ℤ other) }
                ensures overflow {
                    $at usize_bits λ bits. specs.int.FalseIf result.1 (specs.int.Fits bits (self *ℤ other))
                }
            {
                overflowing_mul!($T, self, other)
            }

            // ---- Checking for overflow

            #[inline]
            pub const fn checked_add(self, other: $T) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (specs.int.Fits bits (self +ℤ other)) (self +ℤ other)
                }
            {
                unless_long!(
                    $T,
                    {
                        let wrapped = intrinsics::wrapping_add(self, other);
                        if (wrapped < self) == (other < 0) { Some(wrapped) } else { None }
                    },
                    {
                        let (wrapped, overflows): ($T, bool) = intrinsics::overflowing_add(self, other);
                        if overflows { None } else { Some(wrapped) }
                    }
                )
            }

            #[inline]
            pub const fn checked_sub(self, other: $T) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (specs.int.Fits bits (self -ℤ other)) (self -ℤ other)
                }
            {
                unless_long!(
                    $T,
                    {
                        let wrapped = intrinsics::wrapping_sub(self, other);
                        if (wrapped > self) == (other < 0) { Some(wrapped) } else { None }
                    },
                    {
                        let (wrapped, overflows): ($T, bool) = intrinsics::overflowing_sub(self, other);
                        if overflows { None } else { Some(wrapped) }
                    }
                )
            }

            #[inline]
            pub const fn checked_mul(self, other: $T) -> Option<$T>
                ensures {
                    $at usize_bits λ bits. specs.int.SomeIf result (specs.int.Fits bits (self *ℤ other)) (self *ℤ other)
                }
            {
                let (product, overflows) = overflowing_mul!($T, self, other);
                if overflows { None } else { Some(product) }
            }

            #[inline]
            pub const fn strict_add(self, other: $T) -> $T
                ensures { result ≡ self +ℤ other }
                panics_only_if { $at usize_bits λ bits. ¬ specs.int.Fits bits (self +ℤ other) }
            {
                let Some(value) = self.checked_add(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn strict_sub(self, other: $T) -> $T
                ensures { result ≡ self -ℤ other }
                panics_only_if { $at usize_bits λ bits. ¬ specs.int.Fits bits (self -ℤ other) }
            {
                let Some(value) = self.checked_sub(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            #[inline]
            pub const fn strict_mul(self, other: $T) -> $T
                ensures { result ≡ self *ℤ other }
                panics_only_if { $at usize_bits λ bits. ¬ specs.int.Fits bits (self *ℤ other) }
            {
                let Some(value) = self.checked_mul(other) else {
                    crate::panicking::abort("a strict operation overflowed")
                };
                value
            }

            // ---- Stopping at the ends of the range

            #[inline]
            pub const fn saturating_add(self, other: $T) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.saturated bits (self +ℤ other) }
            {
                unless_long!($T, intrinsics::saturating_add(self, other), {
                    let (wrapped, overflows): ($T, bool) = intrinsics::overflowing_add(self, other);
                    if overflows { (self >> 127) ^ $most } else { wrapped }
                })
            }

            #[inline]
            pub const fn saturating_sub(self, other: $T) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.saturated bits (self -ℤ other) }
            {
                unless_long!($T, intrinsics::saturating_sub(self, other), {
                    let (wrapped, overflows): ($T, bool) = intrinsics::overflowing_sub(self, other);
                    if overflows { (self >> 127) ^ $most } else { wrapped }
                })
            }

            #[inline]
            pub const fn saturating_mul(self, other: $T) -> $T
                ensures { $at usize_bits λ bits. result ≡ specs.int.saturated bits (self *ℤ other) }
            {
                unless_long!($T, intrinsics::saturating_mul(self, other), {
                    let (product, overflows) = overflowing_mul!($T, self, other);
                    if !overflows {
                        product
                    } else if (self < 0) != (other < 0) {
                        -1 - $most
                    } else {
                        $most
                    }
                })
            }

            // ---- Means

            /// The mean, rounded toward 0.
            #[inline]
            pub const fn midpoint(self, other: $T) -> $T
                ensures { result ≡ specs.int.quotient (self +ℤ other) (pos 2) }
            {
                if (self < 0) != (other < 0) {
                    let sum = self + other;
                    return if sum < 0 { (sum + 1) >> 1 } else { sum >> 1 };
                }
                let (least, greatest) = if self < other { (self, other) } else { (other, self) };
                let half = (greatest - least) >> 1;
                if self < 0 { greatest - half } else { least + half }
            }
        }
    )*};
}

each_signed!(arithmetic);
