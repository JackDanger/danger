// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps of arithmetic on numbers that take several words.

use super::each_unsigned;
use crate::intrinsics::{self, wrapping_add, wrapping_sub};
use crate::num::long::{carrying_mul_add_u128, unless_long};

/// Gives MIR's operation at 64 bits, or else the other expression, since fuel declines it at other widths.
macro_rules! at_64_bits {
    (u64, $direct:expr, $other:expr) => {
        $direct
    };
    (usize, $direct:expr, $other:expr) => {
        $direct
    };
    ($T:ident, $direct:expr, $other:expr) => {
        $other
    };
}

macro_rules! carrying {
    ($($T:ident, $Signed:ident, $at:path, $least:literal, $width:expr, $half:expr;)*) => {$(
        impl $T {
            #[inline]
            pub const fn carrying_add(self, other: $T, carry: bool) -> ($T, bool)
                ensures { $at usize_bits λ bits. result.0 + cond result.1 (2 ^ bits) 0 ≡ self + other + cond carry 1 0 }
            {
                at_64_bits!($T, intrinsics::carrying_add(self, other, carry), {
                    let sum = wrapping_add(self, other);
                    let total = wrapping_add(sum, carry as $T);
                    (total, sum < self || total < sum)
                })
            }

            #[inline]
            pub const fn borrowing_sub(self, other: $T, borrow: bool) -> ($T, bool)
                ensures { $at usize_bits λ bits. result.0 + other + cond borrow 1 0 ≡ self + cond result.1 (2 ^ bits) 0 }
            {
                at_64_bits!($T, intrinsics::borrowing_sub(self, other, borrow), {
                    let difference = wrapping_sub(self, other);
                    (wrapping_sub(difference, borrow as $T), self < other || difference < borrow as $T)
                })
            }

            /// The low and high halves of `self * other + carry`.
            #[inline]
            pub const fn carrying_mul(self, other: $T, carry: $T) -> ($T, $T)
                ensures { $at usize_bits λ bits. result.0 + result.1 * 2 ^ bits ≡ self * other + carry }
            {
                unless_long!(
                    $T,
                    intrinsics::carrying_mul_add(self, other, carry, 0),
                    carrying_mul_add_u128(self, other, carry, 0)
                )
            }

            /// The low and high halves of `self * other + carry + term`.
            #[inline]
            pub const fn carrying_mul_add(self, other: $T, carry: $T, term: $T) -> ($T, $T)
                ensures { $at usize_bits λ bits. result.0 + result.1 * 2 ^ bits ≡ self * other + carry + term }
            {
                unless_long!(
                    $T,
                    intrinsics::carrying_mul_add(self, other, carry, term),
                    carrying_mul_add_u128(self, other, carry, term)
                )
            }
        }
    )*};
}

each_unsigned!(carrying);
